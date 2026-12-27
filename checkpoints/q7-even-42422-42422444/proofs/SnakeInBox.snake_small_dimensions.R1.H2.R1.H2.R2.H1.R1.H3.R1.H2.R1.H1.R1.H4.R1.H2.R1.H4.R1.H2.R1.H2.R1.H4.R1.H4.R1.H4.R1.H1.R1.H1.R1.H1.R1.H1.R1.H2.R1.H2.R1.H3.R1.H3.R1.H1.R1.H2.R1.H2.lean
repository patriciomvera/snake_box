import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32830 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386082390) (lf 1071971072872398928) (lf 90117)) (node (lf 12684992653) (lf 1116998268757737524) (lf 12684992653) (lf 12684992653)) (node (lf 8265082710607389065360) (lf 1130484879725854732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640382) (lf 6051198665889813790732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1155085) (lf 112163072213056) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 1053962171786805302) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345441489) (lf 134701180829732) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 7674521155976508391444) (lf 3457325) (lf 3457325))) (node (node (lf 12282159251) (lf 128655343566906) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 1026926276613275712) (lf 14161584323) (lf 14161584323)) (node (lf 7047274597) (lf 138003205521478) (lf 7047274597) (lf 7047274597)) (node (lf 3391851) (lf 1044936278686892054) (lf 3391851) (lf 3391851))) (node (node (lf 158333969637406) (lf 918834391084875820) (lf 158333969637406) (lf 158333969637406)) (node (lf 128107668906121) (lf 1053968763756265558) (lf 128107668906121) (lf 128107668906121)) (node (lf 1666396739890462770) (lf 693629114103578632) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1835015) (lf 122052099489824) (lf 1835015) (lf 1835015)))) (node (node (node (lf 1335431) (lf 11544002604) (lf 1044942872669372484) (lf 1335431)) (node (lf 16040452263) (lf 8456421428) (lf 16040452263) (lf 16040452263)) (node (lf 5973254165) (lf 1103489670777962516) (lf 5973254165) (lf 5973254165)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935))) (node (node (lf 385055) (lf 13691486334) (lf 385055) (lf 385055)) (node (lf 9224227824150620029082) (lf 981890284365807674) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789635) (lf 1130514568285077542) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 936849887495585812) (lf 3391803) (lf 3391803))) (node (node (lf 972878684649324680) (lf 15034024008) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1026932878649893058) (lf 109959619199048) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117020816129425608) (lf 1130534362313244752) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408249) (lf 1044917583901933590) (lf 3408249) (lf 3408249))) (node (node (lf 1859747) (lf 9150449846254446313516) (lf 1859747) (lf 1859747)) (node (lf 129207314800843) (lf 1117018066946818148) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056518695862450) (lf 7453223270889304653832) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112161729118219) (lf 972878685588357156) (lf 112161729118219) (lf 112161729118219)))) (node (node (node (lf 4630814725) (lf 819749700650844204) (lf 8560262142076933308496) (lf 4630814725)) (node (lf 12550824083) (lf 981886985562439734) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 1103503964563554326) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 828753600296828940) (lf 3326221) (lf 3326221))) (node (node (lf 14026940557) (lf 128654404042796) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672815) (lf 102263037804602) (lf 69823216672815) (lf 69823216672815)) (node (lf 125909316706469) (lf 134703731900490) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 7969930269934786052116) (lf 3260743) (lf 3260743))) (node (node (lf 837756402579759250) (lf 15301640278) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 44535120453701) (lf 1053952272424058952) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 7453115184498247565320) (lf 15906676909) (lf 15906676909)) (node (lf 100064618266635) (lf 101165405093914) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 56628540137507) (lf 1026940573351444524) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062963875027697860) (lf 1130484879457419272) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 972878683709308936) (lf 16577781943) (lf 16577781943)) (node (lf 837769590141796363) (lf 1071957877524906022) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 581639) (lf 837769596718497846) (lf 581639) (lf 581639)) (node (lf 105015777091735) (lf 8412616117599299239990) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 138001460477984) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 909804095509413900) (lf 3277083) (lf 3277083))) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028256) (lf 119860459208768) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214782563847118798918) (lf 1103509464806129726) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 972859988789952534) (lf 3408215) (lf 3408215))) (node (node (lf 2214846487) (lf 136354743648356) (lf 2214846487) (lf 2214846487)) (node (lf 57730333810761) (lf 1053967670821339236) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411994799) (lf 8559955857719852957704) (lf 131407411994799) (lf 131407411994799)) (node (lf 11543085063) (lf 12348604448) (lf 11543085063) (lf 11543085063))) (node (node (lf 12550774947) (lf 123157516566580) (lf 12550774947) (lf 12550774947)) (node (lf 14966989007) (lf 1130511267736879112) (lf 14966989007) (lf 14966989007)) (node (lf 9445854496202495295672) (lf 972852292208869384) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 105562176667712) (lf 107764488126532) (lf 105562176667712) (lf 105562176667712))))) (node (node (node (node (lf 155659) (lf 9060728918) (lf 1071984267011932264) (lf 155659)) (node (lf 1062952877763625100) (lf 119860189790260) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1008921229187940496) (lf 134699570216972) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018049) (lf 7231790286609372577804) (lf 17249018049) (lf 17249018049))) (node (node (lf 147337511018506) (lf 112163609083976) (lf 147337511018506) (lf 147337511018506)) (node (lf 1531963) (lf 1053965470321688630) (lf 1531963) (lf 1531963)) (node (lf 140752589668560) (lf 1103500666968145956) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244337) (lf 882786895388737556) (lf 3244337) (lf 3244337))) (node (node (lf 12416376981) (lf 13691781184) (lf 12416376981) (lf 12416376981)) (node (lf 1017928978064244931) (lf 1116998269160849472) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500755017) (lf 134706147213382) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 8191210135125922136086) (lf 3285391) (lf 3285391))) (node (node (lf 19327877153) (lf 819749698637578284) (lf 19327877153) (lf 19327877153)) (node (lf 1044953874766045320) (lf 125359359737956) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 2007251) (lf 101164196823048) (lf 2007251) (lf 2007251)) (node (lf 15436144742) (lf 972891874627551264) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1597603) (lf 12886179904) (lf 8560262135479863541828) (lf 1597603)) (node (lf 532527) (lf 14630764596) (lf 532527) (lf 532527)) (node (lf 52232775720983) (lf 1103509461987557396) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 8781325796003048243212) (lf 3547567) (lf 3547567))) (node (node (lf 1187975) (lf 128653330464874) (lf 1187975) (lf 1187975)) (node (lf 12953559213) (lf 918844287629197370) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 1130522264866586662) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 882786895523250196) (lf 3309887) (lf 3309887))) (node (node (lf 10404224882845061103626) (lf 136352864600136) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026932878649892996) (lf 119860190232648) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1630363545429098570) (lf 1103512765085892696) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506553) (lf 7969930271034297679894) (lf 3506553) (lf 3506553))) (node (node (lf 55528894341157) (lf 1008916279237083180) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398221003) (lf 126458870612070) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8523817079) (lf 7231871349203642138632) (lf 8523817079) (lf 8523817079)) (node (lf 1026915279751708683) (lf 972867685371658276) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 13221568645) (lf 112161730035756) (lf 8781695132953935151192) (lf 13221568645)) (node (lf 1387137825643986964) (lf 7379562420672666271798) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950553) (lf 137999044313114) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 882806691430170636) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 12482723892) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405487) (lf 1053965470590124090) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074085041039229124) (lf 134705745166440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457353) (lf 8560262109091584475156) (lf 3457353) (lf 3457353))) (node (node (lf 981886983952621714) (lf 15302606948) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 48933703852103) (lf 128656551526486) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960551) (lf 5534689829625983565832) (lf 7449960551) (lf 7449960551)) (node (lf 15033491467) (lf 972862187813519386) (lf 15033491467) (lf 15033491467))) (node (node (lf 10847144912192639614982) (lf 1035951071141085228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 1130488177992351752) (lf 1695823) (lf 1695823)) (node (lf 1693419988264484952) (lf 7231979435594699227144) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 1026920777309929483) (lf 936839987327451174) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 1122313) (lf 100066027814966) (lf 1122313) (lf 1122313)) (node (lf 105015642841255) (lf 112162400550966) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357382309134366) (lf 138002265882656) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277089) (lf 7969903243938975268876) (lf 3277089) (lf 3277089))) (node (node (lf 1220629) (lf 15033876534) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 1053954475876499520) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805726957799) (lf 138001863196740) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 15436071014) (lf 4228112411) (lf 4228112411)) (node (lf 99135754527523827993837576) (lf 136353133084792) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407344681134) (lf 6051207670890045292552) (lf 131407344681134) (lf 131407344681134)) (node (lf 425995) (lf 882809985133166624) (lf 425995) (lf 425995))) (node (node (lf 15772115119) (lf 864793387331960884) (lf 15772115119) (lf 15772115119)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 8191264170624869285896) (lf 2105595) (lf 2105595)) (node (lf 1026926274868150283) (lf 1044942878038360132) (lf 1026926274868150283) (lf 1026926274868150283))))) (node (node (node (node (lf 548883) (lf 128657491050507) (lf 972881979022819390) (lf 548883)) (node (lf 909359) (lf 109959619084340) (lf 909359) (lf 909359)) (node (lf 5839151123) (lf 1103496267310956556) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075))) (node (node (lf 95118293049477) (lf 1035937875927810120) (lf 95118293049477) (lf 95118293049477)) (node (lf 172627285393434) (lf 1026920779055136822) (lf 172627285393434) (lf 172627285393434)) (node (lf 7181475939) (lf 1130534359360454692) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 738671707447132180) (lf 3391797) (lf 3391797))) (node (node (lf 14564139159) (lf 125357211287616) (lf 14564139159) (lf 14564139159)) (node (lf 11953940559313576148996) (lf 1026932878649098312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121032777) (lf 1130525565817438282) (lf 8121032777) (lf 8121032777)) (node (lf 3457393) (lf 7674728322658879438870) (lf 3457393) (lf 3457393))) (node (node (lf 6644097059) (lf 1008908582655574060) (lf 6644097059) (lf 6644097059)) (node (lf 12175328513094792527882) (lf 15034171518) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 909801896485847048) (lf 2023635) (lf 2023635)) (node (lf 16644104312) (lf 999917870841004064) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1409359877) (lf 1786012) (lf 1044949469739221062) (lf 1409359877)) (node (lf 3691421747) (lf 136354475212852) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 1103472078725873686) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 8781343810401557757964) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 105564659515436) (lf 1302663) (lf 1302663)) (node (lf 35738356244535) (lf 9150485882748046737466) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 1130531060959739942) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 8781532965983954173972) (lf 3440961) (lf 3440961))) (node (node (lf 102815008792731) (lf 1835212) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630151028807) (lf 8486529204579442917448) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726091) (lf 1103512766159634536) (lf 15906726091) (lf 15906726091)) (node (lf 3416479) (lf 8191327228716233981974) (lf 3416479) (lf 3416479))) (node (node (lf 94569074278532) (lf 119860459044908) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 9150621013826612281444) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800679) (lf 7969741112153366380552) (lf 8523800679) (lf 8523800679)) (node (lf 102258474123275) (lf 855785095410728998) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 11074183301) (lf 94568470003756) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 1008911881861595190) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 137999044624410) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 999900281742016524) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 1785908) (lf 1812127763) (lf 1812127763)) (node (lf 7084410014100092207262) (lf 1035930177333149754) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074085041038983332) (lf 1130511271360757822) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260747) (lf 7674539171474529533974) (lf 3260747) (lf 3260747))) (node (node (lf 103914386137229) (lf 1785982) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 126458468597862) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735143) (lf 828743704423596040) (lf 8523735143) (lf 8523735143)) (node (lf 1278087) (lf 936838887815544864) (lf 1278087) (lf 1278087))) (node (node (lf 127005875364007) (lf 9150638997438796218412) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 1130493675550572552) (lf 7449747535) (lf 7449747535)) (node (lf 141303956300009) (lf 8191210127429340741640) (lf 141303956300009) (lf 141303956300009)) (node (lf 102260353220619) (lf 7969930279830390702118) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 145140366778374) (lf 864793393506025530) (lf 145140366778374) (lf 145140366778374)) (node (lf 135802505322663) (lf 112162400878646) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008928926708908190) (lf 134705744511008) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 8781587004781436207116) (lf 3309861) (lf 3309861))) (node (node (lf 10537312389) (lf 12214845494) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 105561572687936) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 1130531062973005892) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 7231871356900223533078) (lf 3391845) (lf 3391845))) (node (node (lf 6375858207) (lf 900814488306352172) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035269) (lf 136354072559702) (lf 128107132035269) (lf 128107132035269)) (node (lf 909417) (lf 675614715594063880) (lf 909417) (lf 909417)) (node (lf 12886007872) (lf 936856480001851424) (lf 12886007872) (lf 12886007872))) (node (node (lf 128655344124076) (lf 123157785034804) (lf 128655344124076) (lf 128655344124076)) (node (lf 184723389923400) (lf 1130522262853320712) (lf 184723389923400) (lf 184723389923400)) (node (lf 2105581) (lf 8191327221019652587528) (lf 2105581) (lf 2105581)) (node (lf 1117002667811340360) (lf 122058139484230) (lf 1117002667811340360) (lf 1117002667811340360))))) (node (node (node (node (lf 1204357) (lf 15033417739) (lf 8560262132181328658494) (lf 1204357)) (node (lf 1433767) (lf 13691240500) (lf 1433767) (lf 1433767)) (node (lf 680005) (lf 1103464382010146836) (lf 680005) (lf 680005)) (node (lf 3285391) (lf 675616912067182604) (lf 3285391) (lf 3285391))) (node (node (lf 774704907479523460) (lf 14631403676) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819325107) (lf 1116992771602710582) (lf 12819325107) (lf 12819325107)) (node (lf 7181459523) (lf 1103489671985922086) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 747678906701889556) (lf 3359031) (lf 3359031))) (node (node (lf 14564139145) (lf 12885934144) (lf 14564139145) (lf 14564139145)) (node (lf 125907840344261) (lf 119860189904968) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 1103500669920936016) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424627) (lf 909809593067552790) (lf 3424627) (lf 3424627))) (node (node (lf 1368227) (lf 837764097147093036) (lf 1368227) (lf 1368227)) (node (lf 120410282221763) (lf 128657491214442) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 1044909887320227848) (lf 2056371) (lf 2056371)) (node (lf 94561490010123) (lf 855785095276511268) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 2483134469) (lf 15704752234) (lf 1071975465952673862) (lf 2483134469)) (node (lf 12550856883) (lf 136347898544180) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1103489670912180246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 936825693675978764) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 14631141420) (lf 1695903) (lf 1695903)) (node (lf 34638576148527) (lf 1053954475473846330) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603336999258325028) (lf 138001461477438) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227973) (lf 999880487445512212) (lf 3227973) (lf 3227973))) (node (node (lf 120409073885339) (lf 16644669560) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217821732469624815622) (lf 8634112164368642523208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726117) (lf 630578716770140168) (lf 15906726117) (lf 15906726117)) (node (lf 3441023) (lf 8781695096670051434518) (lf 3441023) (lf 3441023))) (node (node (lf 1026915284114751620) (lf 1053936877918928940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 1117019159881777254) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647)) (node (lf 14630158347) (lf 936849888703545382) (lf 14630158347) (lf 14630158347)))) (node (node (node (lf 1105927) (lf 109961632350260) (lf 1105927) (lf 1105927)) (node (lf 11437512780695877238806) (lf 918844287360761910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126021967331868826) (lf 1103509462390210586) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326231) (lf 882782497476739084) (lf 3326231) (lf 3326231))) (node (node (lf 12013707411) (lf 15704342580) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 8412616123096857378880) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273252903) (lf 1130517868430622782) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 855766396733489174) (lf 3244369) (lf 3244369))) (node (node (lf 846763051944411276) (lf 16644833400) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120437257) (lf 125359359623268) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 7453151213295266594824) (lf 8523735087) (lf 8523735087)) (node (lf 109961632350219) (lf 936839987327189024) (lf 109961632350219) (lf 109961632350219))) (node (node (lf 8486322024707295297670) (lf 900819985864507444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 138001058430984) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360920) (lf 7969876220142187741192) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 102263037575179) (lf 882809992917844030) (lf 102263037575179) (lf 102263037575179)))) (node (node (node (lf 900799099506311300) (lf 1026922980091658298) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925142) (lf 1116992771199778870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177917086) (lf 134702523777060) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 6051207677487115059220) (lf 3260711) (lf 3260711))) (node (node (lf 10256777031044682629126) (lf 14631256122) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 119859653361728) (lf 5033746499) (lf 5033746499)) (node (lf 1108013067185963174) (lf 138002265882694) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359079) (lf 8191102048734865047574) (lf 3359079) (lf 3359079))) (node (node (lf 12819095703) (lf 94566456131628) (lf 12819095703) (lf 12819095703)) (node (lf 128106595131529) (lf 136354475212886) (lf 128106595131529) (lf 128106595131529)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947)) (node (lf 1671303) (lf 1071964470836232224) (lf 1671303) (lf 1671303))) (node (node (lf 3020201997) (lf 112163071459380) (lf 3020201997) (lf 3020201997)) (node (lf 114912724066449) (lf 1130531058946473992) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 8781695088973470040072) (lf 1941693) (lf 1941693)) (node (lf 128656551526411) (lf 1044946176573243466) (lf 128656551526411) (lf 128656551526411)))))) (node (node (node (node (node (lf 155653) (lf 126452897726550) (lf 1044953873154637912) (lf 155653)) (node (lf 15906218125) (lf 105561572507700) (lf 15906218125) (lf 15906218125)) (node (lf 941365585509941392) (lf 1103472078054785036) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563509310) (lf 6124985642184786214924) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1206988890263601156) (lf 119859653607488) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16711622839) (lf 1117012566570106934) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564909264) (lf 1103492970386636836) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522861) (lf 7969669061156398088212) (lf 3522861) (lf 3522861))) (node (node (lf 12282224791) (lf 136351925076026) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 8634112159970596012096) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 134705073340486) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 1071957876451164182) (lf 3441003) (lf 3441003))) (node (node (lf 19327623198) (lf 819749695953223724) (lf 19327623198) (lf 19327623198)) (node (lf 972891882211803272) (lf 126452293746774) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023669) (lf 7453178234893030866952) (lf 2023669) (lf 2023669)) (node (lf 1835143) (lf 127550328717344) (lf 1835143) (lf 1835143)))) (node (node (node (lf 1597575) (lf 1278004) (lf 8560226106682844512324) (lf 1597575)) (node (lf 16040583343) (lf 15034171444) (lf 16040583343) (lf 16040583343)) (node (lf 565269) (lf 134700107087892) (lf 565269) (lf 565269)) (node (lf 3449251) (lf 7969669056758351577100) (lf 3449251) (lf 3449251))) (node (node (lf 647199) (lf 125354795368534) (lf 647199) (lf 647199)) (node (lf 12953559227) (lf 1008911882130030650) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 1103496269055787046) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 1044936278552674324) (lf 3440955) (lf 3440955))) (node (node (lf 118759605059720) (lf 125357748158536) (lf 118759605059720) (lf 118759605059720)) (node (lf 918844288368394372) (lf 123159933681736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093896) (lf 1103503968992739416) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424633) (lf 1071939182068809750) (lf 3424633) (lf 3424633))) (node (node (lf 1351717) (lf 864785694911365164) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 125359358984292) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040053) (lf 7969732104954111623176) (lf 2040053) (lf 2040053)) (node (lf 94567060389932) (lf 1044936279626416164) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 9463472261) (lf 837764099160358956) (lf 8781623070961850581072) (lf 9463472261)) (node (lf 837769598262853778) (lf 1008908583326662710) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901705) (lf 1130525562327777302) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 7453232280287582666764) (lf 3162383) (lf 3162383))) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (node (lf 69823216672799) (lf 123159933567034) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307766132933) (lf 134704134553680) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293511) (lf 8191291198819703324692) (lf 3293511) (lf 3293511))) (node (node (lf 981871590655615122) (lf 15435874390) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 48933166964805) (lf 1117002667207360584) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 7674476113383164837896) (lf 15906480301) (lf 15906480301)) (node (lf 105562176487435) (lf 936849887898239002) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 56628540203047) (lf 1053962171115716652) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697804) (lf 1103464381204840456) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136356019617974) (lf 999900281473581064) (lf 136356019617974) (lf 136356019617974)) (node (lf 864791188308672519) (lf 882796791127900198) (lf 864791188308672519) (lf 864791188308672519)))) (node (node (node (lf 1122439) (lf 864791194482769974) (lf 1122439) (lf 1122439)) (node (lf 101717107859607) (lf 8633977046484216512566) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364418591) (lf 134703328296992) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178785) (lf 936825693676290060) (lf 3178785) (lf 3178785))) (node (node (lf 12013756563) (lf 109963377180726) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 123158994092096) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118798886) (lf 1130531062570352702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 999881586956828694) (lf 3424599) (lf 3424599))) (node (node (lf 4228128799) (lf 15301853284) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852041) (lf 1117018065604640868) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407344877774) (lf 8781316786604770230280) (lf 131407344877774) (lf 131407344877774)) (node (lf 11543830572) (lf 114361557975072) (lf 11543830572) (lf 11543830572))) (node (node (lf 15772000419) (lf 1026920777309929524) (lf 15772000419) (lf 15772000419)) (node (lf 16040730831) (lf 134699301781512) (lf 16040730831) (lf 16040730831)) (node (lf 2056427) (lf 999873890375745544) (lf 2056427) (lf 2056427)) (node (lf 105558888153099) (lf 936856486981271620) (lf 105558888153099) (lf 105558888153099))))) (node (node (node (node (lf 286731) (lf 8456421387) (lf 882809985267433534) (lf 286731)) (node (lf 1433647) (lf 123158724673588) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 137998105100300) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 666609715362562060) (lf 17248821441) (lf 17248821441))) (node (node (lf 95118293082253) (lf 109961632464968) (lf 95118293082253) (lf 95118293082253)) (node (lf 172627486793778) (lf 1117015865104990262) (lf 172627486793778) (lf 172627486793778)) (node (lf 140752589619408) (lf 1103503965503078436) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260721) (lf 81368558338068) (lf 3260721) (lf 3260721))) (node (node (lf 14563860629) (lf 12885606464) (lf 14563860629) (lf 14563860629)) (node (lf 1613893) (lf 112163608510536) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 138004682096710) (lf 8121032805) (lf 8121032805)) (node (lf 3375473) (lf 8560145016600784257046) (lf 3375473) (lf 3375473))) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 8560262142083443753096) (lf 126458871365734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2007219) (lf 855758700152094728) (lf 2007219) (lf 2007219)) (node (lf 15435874315) (lf 999913472794427424) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 873787397950718084) (lf 13423050824) (lf 936859778536783942) (lf 873787397950718084)) (node (lf 532525) (lf 125359358771252) (lf 532525) (lf 532525)) (node (lf 65426915254343) (lf 1130531059751780372) (lf 65426915254343) (lf 65426915254343)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707))) (node (node (lf 1302673) (lf 11543150636) (lf 1302673) (lf 1302673)) (node (lf 12953559197) (lf 900822185827434554) (lf 12953559197) (lf 12953559197)) (node (lf 15772442819) (lf 1103503965637296166) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 7674728321559367811092) (lf 3350935) (lf 3350935))) (node (node (lf 1270031589404983306) (lf 13422805064) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 47833655337027) (lf 1053965471529648200) (lf 47833655337027) (lf 47833655337027)) (node (lf 199018987479138) (lf 1130534362850115672) (lf 199018987479138) (lf 199018987479138)) (node (lf 3539321) (lf 8191291199919214952470) (lf 3539321) (lf 3539321))) (node (node (lf 10773348923200854310916) (lf 8412616112101741101100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173263995074) (lf 1117021365481701482) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8121147495) (lf 747672309632122888) (lf 8121147495) (lf 8121147495)) (node (lf 1053936877918584843) (lf 8191327236412815376420) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 10000375941) (lf 119858311430188) (lf 10000375941) (lf 10000375941)) (node (lf 169328347742228) (lf 918839889314185270) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711885001) (lf 1130494776270176282) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 101164465569804) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 12885426228) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405471) (lf 123157785591866) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074085041039229092) (lf 138004280049768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162443) (lf 8560289130689348747284) (lf 3162443) (lf 3162443))) (node (node (lf 86322065875085) (lf 15436824678) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 13691240534) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735147) (lf 666607513789169672) (lf 8523735147) (lf 8523735147)) (node (lf 136348502523915) (lf 8560262112390119358490) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 10847144912193109417990) (lf 1053965469650599980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 134699301470216) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 855758700689211400) (lf 206716307161192) (lf 206716307161192)) (node (lf 864793387331960843) (lf 972868784883286054) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 145136138895364) (lf 1026920781068402742) (lf 145136138895364) (lf 145136138895364)) (node (lf 105015642841239) (lf 119860459126838) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 138002668584992) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 8560199054298754662412) (lf 3326241) (lf 3326241))) (node (node (lf 3556941843) (lf 125356540198966) (lf 3556941843) (lf 3556941843)) (node (lf 140750441922748) (lf 112163071967296) (lf 140750441922748) (lf 140750441922748)) (node (lf 131407277777063) (lf 1103496271069052996) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342687) (lf 7969732112650693017622) (lf 3342687) (lf 3342687))) (node (node (lf 6375596059) (lf 136355146301546) (lf 6375596059) (lf 6375596059)) (node (lf 99135754527527676485877768) (lf 15034171478) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407076245678) (lf 6124994647185017716744) (lf 131407076245678) (lf 131407076245678)) (node (lf 12214919222) (lf 104458302767136) (lf 12214919222) (lf 12214919222))) (node (node (lf 15772115107) (lf 900822184887795764) (lf 15772115107) (lf 15772115107)) (node (lf 1071978771065200842) (lf 1103496267042521096) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056429) (lf 7969930263337716285448) (lf 2056429) (lf 2056429)) (node (lf 105561572507659) (lf 1071964475802632260) (lf 105561572507659) (lf 105561572507659))))) (node (node (node (node (lf 548899) (lf 14630764555) (lf 7674755366246876266558) (lf 548899)) (node (lf 4228243495) (lf 14631403572) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1103500665357533196) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 112710479093893) (lf 1053952274437324872) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819341499) (lf 1035927978309894198) (lf 12819341499) (lf 12819341499)) (node (lf 6778806339) (lf 134702523793446) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 7674584206371291693076) (lf 3424565) (lf 3424565))) (node (node (lf 12416360585) (lf 126456722931776) (lf 12416360585) (lf 12416360585)) (node (lf 112713432342723) (lf 1053954476413370440) (lf 112713432342723) (lf 112713432342723)) (node (lf 13282196222757368004680) (lf 1103509465611436106) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3482023) (lf 7969876227838769135638) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 8412553061706957799468) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 1053968771272491110) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 936823494652723208) (lf 2023603) (lf 2023603)) (node (lf 16643981323) (lf 1044953867785797664) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 2483101701) (lf 1835164) (lf 1071971067906097222) (lf 2483101701)) (node (lf 3959857203) (lf 15033417780) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1130494776001740822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 747674506507845644) (lf 3260681) (lf 3260681))) (node (node (lf 1433735) (lf 109962706092076) (lf 1433735) (lf 1433735)) (node (lf 35738356244527) (lf 900822188511789114) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603338648727339076) (lf 1103512761730449446) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522881) (lf 909808493555925012) (lf 3522881) (lf 3522881))) (node (node (lf 120407194837147) (lf 15302492260) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687899719) (lf 8634103157169387765832) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 5460866824533992112136) (lf 16040943819) (lf 16040943819)) (node (lf 3359103) (lf 8560262110191096102934) (lf 3359103) (lf 3359103))) (node (node (lf 125355869642914) (lf 123158993928236) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 1035953267077333092) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 8191102041038283653128) (lf 8523800663) (lf 8523800663)) (node (lf 105557411659787) (lf 882806693175001126) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 13221666949) (lf 100066027552820) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 8412580088802280210486) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 1130514567479771162) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 1044936278015803404) (lf 3227927) (lf 3227927))) (node (node (lf 5570224147) (lf 1835060) (lf 5570224147) (lf 5570224147)) (node (lf 864796144299327662) (lf 918844288031850560) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892455) (lf 134702925660222) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 8191048005539336503318) (lf 3342667) (lf 3342667))) (node (node (lf 86321998758028) (lf 15302656100) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259986953) (lf 128657491853418) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927759) (lf 7010429355525432049672) (lf 7449927759) (lf 7449927759)) (node (lf 1277963) (lf 101166210138144) (lf 1277963) (lf 1277963))) (node (node (lf 819750800901554310) (lf 1053936879261270060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185305) (lf 882780298453483528) (lf 141303956185305) (lf 141303956185305)) (node (lf 119859250151435) (lf 8191327237512327004198) (lf 119859250151435) (lf 119859250151435)))) (node (node (node (lf 9731907717) (lf 900822190525055034) (lf 9731907717) (lf 9731907717)) (node (lf 135802505322647) (lf 119858981945398) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269373598) (lf 138004682096672) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162407) (lf 8191327223218675843084) (lf 3162407) (lf 3162407))) (node (node (lf 85771907383428) (lf 105565599039546) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 123159933616192) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996386) (lf 1103512763743715396) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424613) (lf 747680006213517334) (lf 3424613) (lf 3424613))) (node (node (lf 10671579287) (lf 112161729183788) (lf 10671579287) (lf 10671579287)) (node (lf 114912455598217) (lf 14630764630) (lf 114912455598217) (lf 114912455598217)) (node (lf 909393) (lf 7453160220494521352200) (lf 909393) (lf 909393)) (node (lf 12885426187) (lf 972885277557686304) (lf 12885426187) (lf 12885426187))) (node (node (lf 128655344107682) (lf 1035930175722176564) (lf 128655344107682) (lf 128655344107682)) (node (lf 123709085573325) (lf 1103503963624030216) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105533) (lf 8560262102494514708488) (lf 2105533) (lf 2105533)) (node (lf 13691314262) (lf 127555697705030) (lf 13691314262) (lf 13691314262))))) (node (node (node (node (lf 1335429) (lf 1053967664244621323) (lf 8781623061066245931070) (lf 1335429)) (node (lf 1564847) (lf 14630436916) (lf 1564847) (lf 1564847)) (node (lf 679957) (lf 1103472078591655956) (lf 679957) (lf 679957)) (node (lf 3293443) (lf 6124994649384040972300) (lf 3293443) (lf 3293443))) (node (node (lf 918820095555379332) (lf 15034056860) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105015911276699) (lf 7379562422871689527354) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181459491) (lf 134701315047462) (lf 7181459491) (lf 7181459491)) (node (lf 3424567) (lf 7969741118750436147220) (lf 3424567) (lf 3424567))) (node (node (lf 101165137297544) (lf 13691846728) (lf 101165137297544) (lf 101165137297544)) (node (lf 112713432342661) (lf 123158724788296) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835899593) (lf 1130525566220091472) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506547) (lf 936831191234428950) (lf 3506547) (lf 3506547))) (node (node (lf 12013854883) (lf 7379562415175108132908) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 136354072608888) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 1071931485487104008) (lf 1859795) (lf 1859795)) (node (lf 819749693805658123) (lf 101166076182564) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 4630618117) (lf 16644276344) (lf 1071978764487606342) (lf 4630618117)) (node (lf 12282388643) (lf 7379535399074901999670) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 137998776188950) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 972854491231813644) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 15033794604) (lf 1695919) (lf 1695919)) (node (lf 69823216705591) (lf 112162669314106) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727093284) (lf 134703329247300) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162439) (lf 1044916484390305812) (lf 3162439) (lf 3162439))) (node (node (lf 120407194820755) (lf 1671294) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726093) (lf 6124949611188743929864) (lf 15906726093) (lf 15906726093)) (node (lf 3473791) (lf 936833390257373210) (lf 3473791) (lf 3473791))) (node (node (lf 125355869642884) (lf 1116987273641639980) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724033677) (lf 1103458883646619656) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 101164197134344) (lf 7986667575) (lf 7986667575)) (node (lf 125351036878855) (lf 972878685722574886) (lf 125351036878855) (lf 125351036878855)))) (node (node (node (lf 73735) (lf 14631010356) (lf 73735) (lf 73735)) (node (lf 105015777091763) (lf 900819986804178998) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126021967331803290) (lf 1130534358689366042) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 7969876222341210996748) (lf 3162395) (lf 3162395))) (node (node (lf 14161191059) (lf 16643981364) (lf 14161191059) (lf 14161191059)) (node (lf 860289795624386718) (lf 8633977051981774651456) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808365639) (lf 1103500668712976446) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 882787994900365334) (lf 3342673) (lf 3342673))) (node (node (lf 103364630315148) (lf 1835134) (lf 103364630315148) (lf 103364630315148)) (node (lf 57730333745221) (lf 128657894506602) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324327) (lf 7674512142180183867400) (lf 69826438324327) (lf 69826438324327)) (node (lf 13691486343) (lf 1044926379994693664) (lf 13691486343) (lf 13691486343))) (node (node (lf 11745468579) (lf 112162400288820) (lf 11745468579) (lf 11745468579)) (node (lf 7449731143) (lf 1103486371437723656) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812360888) (lf 8191237149027105013768) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 900825483422728199) (lf 972881985465417790) (lf 900825483422728199) (lf 900825483422728199)))) (node (node (node (lf 106507) (lf 1053944577855930426) (lf 106507) (lf 106507)) (node (lf 9076626847213796245654) (lf 100064014549046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 1103486373316771876) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 6124994653782087483412) (lf 3309863) (lf 3309863))) (node (node (lf 10256777044238822162438) (lf 15033909306) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5570617411) (lf 1053965470992777280) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365787996326) (lf 134704133701702) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457383) (lf 882806692101259286) (lf 3457383) (lf 3457383))) (node (node (lf 14966579351) (lf 6863008545114027376684) (lf 14966579351) (lf 14966579351)) (node (lf 128107668971721) (lf 15033417814) (lf 128107668971721) (lf 128107668971721)) (node (lf 974899) (lf 8559964864919107715080) (lf 974899) (lf 974899)) (node (lf 1671179) (lf 111055641034784) (lf 1671179) (lf 1671179))) (node (node (lf 164929764360204) (lf 119859652853812) (lf 164929764360204) (lf 164929764360204)) (node (lf 123709085556881) (lf 1103512759717183496) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058959936815292) (lf 5534689831825006821388) (lf 1153058959936815292) (lf 1153058959936815292)) (node (lf 14630838358) (lf 972891881070067792) (lf 14630838358) (lf 14630838358)))))) (node (node (node (node (node (lf 286725) (lf 126450683002891) (lf 1071975470918910040) (lf 286725)) (node (lf 103915460010125) (lf 112163608395828) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 134702523580428) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884026638398) (lf 828743704692031500) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 147335430619140) (lf 1053947876390813760) (lf 147335430619140) (lf 147335430619140)) (node (lf 16711688377) (lf 119858982273078) (lf 16711688377) (lf 16711688377)) (node (lf 123709958062288) (lf 1130514568150859812) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178801) (lf 8559964871516177481748) (lf 3178801) (lf 3178801))) (node (node (lf 819742003734659206) (lf 12483280954) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 9150639008433912496192) (lf 14161633475) (lf 14161633475)) (node (lf 8121032807) (lf 138003608223814) (lf 8121032807) (lf 8121032807)) (node (lf 3457387) (lf 855766397270605846) (lf 3457387) (lf 3457387))) (node (node (lf 158333969637406) (lf 981884785868062764) (lf 158333969637406) (lf 158333969637406)) (node (lf 1044949476249731208) (lf 128651317035094) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056437) (lf 738665108095631368) (lf 2056437) (lf 2056437)) (node (lf 15301927012) (lf 130849266253856) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1335443) (lf 12215091254) (lf 8781587035567761784900) (lf 1335443)) (node (lf 4362461229) (lf 128657491050548) (lf 4362461229) (lf 4362461229)) (node (lf 1531272257321074708) (lf 1130517865612050452) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3482023) (lf 8191029985643268849676) (lf 3482023) (lf 3482023))) (node (node (lf 647215) (lf 15034171548) (lf 647215) (lf 647215)) (node (lf 12685107373) (lf 8412580091001303466042) (lf 12685107373) (lf 12685107373)) (node (lf 15772475619) (lf 1130517866820010022) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 7674701299961603538964) (lf 3473723) (lf 3473723))) (node (node (lf 118759605043336) (lf 126457259802696) (lf 118759605043336) (lf 118759605043336)) (node (lf 1026930679425286276) (lf 1026940575230492744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080077512) (lf 1103509466550960216) (lf 136355080077512) (lf 136355080077512)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251))) (node (node (lf 29140078338083) (lf 900814489246040108) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300482) (lf 1053968771675144294) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007269) (lf 828753600028393480) (lf 2007269) (lf 2007269)) (node (lf 94563771711499) (lf 8560172045895129923620) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 10000343173) (lf 864785696924631084) (lf 8781650092559614853200) (lf 10000343173)) (node (lf 169328347856932) (lf 8412553067204515938358) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930377) (lf 1103509462121775126) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 7969741114352389636108) (lf 3211535) (lf 3211535))) (node (node (lf 114358941221000) (lf 11543756844) (lf 114358941221000) (lf 114358941221000)) (node (lf 96111964126363120197550110) (lf 119859250708538) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108474179749) (lf 134704671424600) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 8560226080294565445652) (lf 3342663) (lf 3342663))) (node (node (lf 981886983952629915) (lf 1032278) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 57729259987013) (lf 125358016594006) (lf 57729259987013) (lf 57729259987013)) (node (lf 1067481769849749676) (lf 7969624018563054534664) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 13691314187) (lf 1044936278955327514) (lf 13691314187) (lf 13691314187))) (node (node (lf 10846928735012479320070) (lf 1117012565899018284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062962225558880396) (lf 1130485978969063432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 1044936277747367944) (lf 2039929) (lf 2039929)) (node (lf 864791188308672523) (lf 7969876236634862157862) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 1237127) (lf 900819991501799478) (lf 1237127) (lf 1237127)) (node (lf 135802102669479) (lf 9150485880549023481910) (lf 135802102669479) (lf 135802102669479)) (node (lf 1576312102153994270) (lf 16442245152) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211553) (lf 972854491232124940) (lf 3211553) (lf 3211553))) (node (node (lf 14161240211) (lf 13691699254) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 1026932878112227392) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777123) (lf 1130534361105285182) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 1044917583901622294) (lf 3490135) (lf 3490135))) (node (node (lf 6375612447) (lf 128658296356966) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874249) (lf 1117021364139524202) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407344877742) (lf 5682272789415183171592) (lf 131407344877742) (lf 131407344877742)) (node (lf 11543085067) (lf 118759604551712) (lf 11543085067) (lf 11543085067))) (node (node (lf 15772115117) (lf 1116992771199516724) (lf 15772115117) (lf 15772115117)) (node (lf 14966972619) (lf 137997836664840) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 1044909887320539144) (lf 2056411) (lf 2056411)) (node (lf 119859652853767) (lf 972885284000301124) (lf 119859652853767) (lf 119859652853767))))) (node (node (node (node (lf 548875) (lf 125358956118027) (lf 7969876249829001691198) (lf 548875)) (node (lf 385063) (lf 1026930672914726964) (lf 385063) (lf 385063)) (node (lf 712787) (lf 1103492968776024076) (lf 712787) (lf 712787)) (node (lf 141303889002688) (lf 7453151215494289850380) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 112710479126669) (lf 119860190478408) (lf 112710479126669) (lf 112710479126669)) (node (lf 1414164371814629402) (lf 123157517156406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 1103509463061299236) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 936830091722489876) (lf 3309873) (lf 3309873))) (node (node (lf 12416376969) (lf 14631305280) (lf 12416376969) (lf 12416376969)) (node (lf 4899512387) (lf 119860459274312) (lf 4899512387) (lf 4899512387)) (node (lf 7047258185) (lf 1103496271471706186) (lf 7047258185) (lf 7047258185)) (node (lf 3408241) (lf 8781505945485701529622) (lf 3408241) (lf 3408241))) (node (node (lf 2617548835) (lf 7379535393577343860780) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 128657894621290) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 882780298318970888) (lf 2056439) (lf 2056439)) (node (lf 15704580202) (lf 1044949469739221024) (lf 15704580202) (lf 15704580202)))) (node (node (node (lf 1089541) (lf 1671324) (lf 972891874627551302) (lf 1089541)) (node (lf 167130062766124) (lf 126458870415412) (lf 167130062766124) (lf 167130062766124)) (node (lf 48934106488855) (lf 1130488178931875862) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 693631313126834188) (lf 3178761) (lf 3178761))) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (node (lf 12684992669) (lf 1008916280176607290) (lf 12684992669) (lf 12684992669)) (node (lf 15772442787) (lf 1130525563401519142) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 7969876226739257507860) (lf 3375425) (lf 3375425))) (node (node (lf 10404224882845061103626) (lf 1671254) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 56629748359235) (lf 1117015866312949832) (lf 56629748359235) (lf 56629748359235)) (node (lf 199018987479114) (lf 1103509466953613406) (lf 199018987479114) (lf 199018987479114)) (node (lf 3187075) (lf 8560226081394077073430) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 8633977040986658373676) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173398212802) (lf 128657893867626) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479)) (node (lf 94566456066059) (lf 8560262117887677497380) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 11074117765) (lf 1053936881274535980) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 864791189785149494) (lf 1499191) (lf 1499191)) (node (lf 136354476007624) (lf 1130507970409906202) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326223) (lf 936849886958714892) (lf 3326223) (lf 3326223))) (node (node (lf 3422724115) (lf 13422362676) (lf 3422724115) (lf 3422724115)) (node (lf 105015911309487) (lf 1026922978078392378) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003056068993060733092) (lf 134706147819630) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195211) (lf 693636808134836246) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186389) (lf 15705260138) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453641) (lf 15034171596) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960527) (lf 6051198663690790535176) (lf 7449960527) (lf 7449960527)) (node (lf 9060728843) (lf 747687700647411744) (lf 9060728843) (lf 9060728843))) (node (node (lf 88859811120685952352403462) (lf 1117015864433901612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 137997836353544) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 7453340364479616499720) (lf 206716307161176) (lf 206716307161176)) (node (lf 900822184887795723) (lf 999890383050162214) (lf 900822184887795723) (lf 900822184887795723)))) (node (node (node (lf 1188989884648439812) (lf 1053942378832674870) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 100617327796375) (lf 123158994010166) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195679) (lf 134704670638112) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 7969930265536739541004) (lf 3178789) (lf 3178789))) (node (node (lf 3556941829) (lf 126456051843126) (lf 3556941829) (lf 3556941829)) (node (lf 140750441922744) (lf 119859653034048) (lf 140750441922744) (lf 140750441922744)) (node (lf 135805324288167) (lf 1103500669115629636) (lf 135805324288167) (lf 135805324288167)) (node (lf 3514795) (lf 8191093041535610290198) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 15704506474) (lf 4228112407) (lf 4228112407)) (node (lf 99135754527527676485861384) (lf 125358956118102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1076488969238724782) (lf 828744803935240200) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 12483354682) (lf 936853181466918944) (lf 12483354682) (lf 12483354682))) (node (node (lf 102266259734690) (lf 112162668757044) (lf 102266259734690) (lf 102266259734690)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 8191291192222633558024) (lf 2056381) (lf 2056381)) (node (lf 112163608395787) (lf 114361557975110) (lf 112163608395787) (lf 112163608395787))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125359359058020) (lf 7969930293024530235454) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 15034056756) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1103509461450686476) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907))) (node (node (lf 112711552835717) (lf 1117002669220626504) (lf 112711552835717) (lf 112711552835717)) (node (lf 105016045559963) (lf 9150639002936354357302) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778806307) (lf 138001058676774) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 8191093040436098662420) (lf 3473717) (lf 3473717))) (node (node (lf 14563844233) (lf 128655746220096) (lf 14563844233) (lf 14563844233)) (node (lf 125907571876035) (lf 1117004871196672072) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835916005) (lf 1103512764146368586) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359091) (lf 8191237156723686408214) (lf 3359091) (lf 3359091))) (node (node (lf 1351843) (lf 8633913990591875072044) (lf 1351843) (lf 1351843)) (node (lf 120410416455883) (lf 126458467958886) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 972852292208558088) (lf 2056419) (lf 2056419)) (node (lf 1106046) (lf 1071975465952673824) (lf 1106046) (lf 1106046)))) (node (node (node (lf 4630585349) (lf 15302099044) (lf 999917870841004102) (lf 4630585349)) (node (lf 3557187619) (lf 125352782102580) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 134702523662358) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 76970511826956) (lf 3293449) (lf 3293449))) (node (node (lf 1695879) (lf 13691617324) (lf 1695879) (lf 1695879)) (node (lf 69823350956091) (lf 1026932877709574202) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727339044) (lf 1130534359494672422) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3547567) (lf 936830091722801172) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 15436709990) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 9150611991234194735176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442827) (lf 5534653800828964536328) (lf 15772442827) (lf 15772442827)) (node (lf 3383707) (lf 8781623039076013375510) (lf 3383707) (lf 3383707))) (node (node (lf 1026915284114751620) (lf 112161729789996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 9150639028225121796196) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 8560036922513145774088) (lf 8523800631) (lf 8523800631)) (node (lf 13690634247) (lf 101166210400294) (lf 13690634247) (lf 13690634247)))) (node (node (node (lf 13221798021) (lf 102265050841140) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 8633941017687197483062) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 1130517866014703642) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 7453340366678639755276) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 15301640244) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299327646) (lf 900825484362317888) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029942616135) (lf 138001460543550) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 738672804677025814) (lf 3178833) (lf 3178833))) (node (node (lf 103364630364308) (lf 15436873830) (lf 103364630364308) (lf 103364630364308)) (node (lf 48933703852101) (lf 136354073247864) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927727) (lf 7231790284410349322248) (lf 7449927727) (lf 7449927727)) (node (lf 94568469331979) (lf 882796790993436704) (lf 94568469331979) (lf 94568469331979))) (node (node (lf 1035923583015338118) (lf 1116987274044571692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1130494775062216712) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185273) (lf 7453367386077380771848) (lf 141303956185273) (lf 141303956185273)) (node (lf 1026922976333217803) (lf 8560262118987189125158) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 13490004101) (lf 112162669559866) (lf 13490004101) (lf 13490004101)) (node (lf 135801968320663) (lf 123157516828726) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 1103473179177041956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 8560262104693537964044) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1053962172457893952) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1130534361507938372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457381) (lf 7674593214670058078230) (lf 3457381) (lf 3457381))) (node (node (lf 12819095707) (lf 1053936877918650412) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906181) (lf 125359358771286) (lf 128107668906181) (lf 128107668906181)) (node (lf 860241) (lf 7674521149379438624776) (lf 860241) (lf 860241)) (node (lf 13422878792) (lf 999906875724562464) (lf 13422878792) (lf 13422878792))) (node (node (lf 128655344124066) (lf 102263037575220) (lf 128655344124066) (lf 128655344124066)) (node (lf 123709085573321) (lf 1130525561388253192) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007277) (lf 8781623031379431981064) (lf 2007277) (lf 2007277)) (node (lf 125358016880740) (lf 130854232637510) (lf 125358016880740) (lf 125358016880740))))) (node (node (node (node (lf 1597573) (lf 125352782102539) (lf 936856480001867844) (lf 1597573)) (node (lf 1958063) (lf 15033090100) (lf 1958063) (lf 1958063)) (node (lf 729157) (lf 1103473178103300116) (lf 729157) (lf 729157)) (node (lf 3318163) (lf 7231799293808627335180) (lf 3318163) (lf 3318163))) (node (node (lf 918828891648401540) (lf 125358017052772) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819325083) (lf 918839889582620730) (lf 12819325083) (lf 12819325083)) (node (lf 15504023779) (lf 137999849930790) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 882806691967041556) (lf 3522871) (lf 3522871))) (node (node (lf 118757323341960) (lf 13422477384) (lf 118757323341960) (lf 118757323341960)) (node (lf 125907571875973) (lf 1026930672914841672) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117020816129425608) (lf 1103509466014089296) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3252619) (lf 972859988790263830) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 981890283426283564) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 1035953273654001764) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 828752500516749320) (lf 1859763) (lf 1859763)) (node (lf 837764092583575563) (lf 909828290805055524) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 2483200005) (lf 1278078) (lf 8560226109981379395658) (lf 2483200005)) (node (lf 12282388627) (lf 918836590779252790) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 1130514567211335702) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 999876089398689804) (lf 3244301) (lf 3244301))) (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 69823216705583) (lf 123157785264186) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474425541) (lf 16443179078) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 1071938082557181972) (lf 3211591) (lf 3211591))) (node (node (lf 120409073901723) (lf 1785942) (lf 120409073901723) (lf 120409073901723)) (node (lf 98531217821735768159698950) (lf 1035937873914544200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 828739306377019400) (lf 15906726061) (lf 15906726061)) (node (lf 3539327) (lf 828753601236353050) (lf 3539327) (lf 3539327))) (node (node (lf 1368103) (lf 94566456410156) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1130480481410842632) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130791) (lf 909828288926007304) (lf 16712130791) (lf 16712130791)) (node (lf 125351036878859) (lf 999900283486847014) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 188423) (lf 126454307012660) (lf 188423) (lf 188423)) (node (lf 101717107957927) (lf 981894682143948854) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020317460381850) (lf 134701180551200) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 8560172032700990390284) (lf 3195163) (lf 3195163))) (node (node (lf 10403111059) (lf 1032244) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 900825487046672448) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 1130522266477199422) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 82468069965846) (lf 3391829) (lf 3391829))) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 136354475901048) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 7969660047360073564168) (lf 61030076833871) (lf 61030076833871)) (node (lf 128653330300939) (lf 104465953177632) (lf 128653330300939) (lf 128653330300939))) (node (node (lf 12550791341) (lf 100061329932340) (lf 12550791341) (lf 12550791341)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812229816) (lf 8560172030501967134728) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 900825483422728203) (lf 1044939579503476798) (lf 900825483422728203) (lf 900825483422728203)))) (node (node (node (lf 221195) (lf 102265051398202) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 123159933534262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490649) (lf 1130507971080994852) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 7231799298206673846292) (lf 3326247) (lf 3326247))) (node (node (lf 10256777044239291965446) (lf 125356808634426) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6644359235) (lf 1117015865776078912) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720846502) (lf 138002668585030) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3228009) (lf 101165136658454) (lf 3228009) (lf 3228009))) (node (node (lf 14966841503) (lf 7084369473998944649260) (lf 14966841503) (lf 14966841503)) (node (lf 119311039013001) (lf 1053967664244621398) (lf 119311039013001) (lf 119311039013001)) (node (lf 811059) (lf 693629111553441800) (lf 811059) (lf 811059)) (node (lf 1106006) (lf 114354578571296) (lf 1106006) (lf 1106006))) (node (node (lf 11611185293) (lf 1026926274868150324) (lf 11611185293) (lf 11611185293)) (node (lf 123709085524113) (lf 1130534357481406472) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438225983) (lf 5682263784414951669772) (lf 69826438225983) (lf 69826438225983)) (node (lf 15033491542) (lf 999913478834339920) (lf 15033491542) (lf 15033491542)))))) (node (node (node (node (node (lf 548869) (lf 136348502523990) (lf 1044957171689521246) (lf 548869)) (node (lf 130303739076749) (lf 109956934729780) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 1130507969470382092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 7010429357724455305228) (lf 17249018081) (lf 17249018081))) (node (node (lf 1206988890263601156) (lf 105563586281536) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 136352328261814) (lf 1026943872557416502) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589668568) (lf 1103496268921569316) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211569) (lf 8559982885914686996500) (lf 3211569) (lf 3211569))) (node (node (lf 10134659209) (lf 109964048269376) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 1053947874377547840) (lf 15235375299) (lf 15235375299)) (node (lf 7047274569) (lf 134705744511046) (lf 7047274569) (lf 7047274569)) (node (lf 3539307) (lf 7674701301061115166742) (lf 3539307) (lf 3539307))) (node (node (lf 158333969637406) (lf 8633895976193365557292) (lf 158333969637406) (lf 158333969637406)) (node (lf 1044953874296242312) (lf 136347898544214) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007267) (lf 747672307484590088) (lf 2007267) (lf 2007267)) (node (lf 15301640203) (lf 936859778536783904) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1597587) (lf 12483526714) (lf 8191327254005001420868) (lf 1597587)) (node (lf 385069) (lf 136354072559668) (lf 385069) (lf 385069)) (node (lf 52232775721031) (lf 1103500665894404116) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 8559964867118130970636) (lf 3514795) (lf 3514795))) (node (node (lf 9961593105864873558022) (lf 125354795581540) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12685107357) (lf 8633941019886220738618) (lf 12685107357) (lf 12685107357)) (node (lf 15504007363) (lf 1103500667102363686) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8560145015501272629268) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 128656283091016) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 1117012567778066504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 1130531064315183192) (lf 1925227) (lf 1925227)) (node (lf 3473785) (lf 8560199059796312801302) (lf 3473785) (lf 3473785))) (node (node (lf 55528894275619) (lf 981894681472860204) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053955576194228418) (lf 1117019166458445926) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543)) (node (lf 119858310512651) (lf 936838887815823396) (lf 119858310512651) (lf 119858310512651)))) (node (node (node (lf 11074084997) (lf 900814493943660588) (lf 8560289168072744091736) (lf 11074084997)) (node (lf 169328347856916) (lf 8633913996089433210934) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101272265) (lf 1130534358420930582) (lf 15101272265) (lf 15101272265)) (node (lf 3244303) (lf 8191102043237306908684) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 12214255668) (lf 1204243) (lf 1204243)) (node (lf 106115691405495) (lf 1026943872825851962) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307497435301) (lf 134705074077790) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424585) (lf 8781587009179482718228) (lf 3424585) (lf 3424585))) (node (node (lf 981886983818403986) (lf 1835226) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 40136939708425) (lf 126457528238166) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8190984947447971807240) (lf 1957999) (lf 1957999)) (node (lf 9060401163) (lf 936833390257684506) (lf 9060401163) (lf 9060401163))) (node (node (lf 10847144907794593103878) (lf 119858311184428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027648652) (lf 1103466580228128776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66528440295513) (lf 1071957875511640072) (lf 66528440295513) (lf 66528440295513)) (node (lf 119858981683211) (lf 8191237165519779430438) (lf 119858981683211) (lf 119858981683211)))) (node (node (node (lf 1368199) (lf 112162401124406) (lf 1368199) (lf 1368199)) (node (lf 135802102669463) (lf 900819989488533558) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913288357382309134366) (lf 134703730999328) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244321) (lf 1071933684510670860) (lf 3244321) (lf 3244321))) (node (node (lf 7748434236364146507923) (lf 14631223350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624304824) (lf 1035940077366984768) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108608643239) (lf 134703328313412) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277151) (lf 738672806958759958) (lf 3277151) (lf 3277151))) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745161) (lf 128656551690346) (lf 57730333745161) (lf 57730333745161)) (node (lf 1076488969238724782) (lf 675614713043927048) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1105972) (lf 127555697704992) (lf 1105972) (lf 1105972))) (node (node (lf 12550791331) (lf 100064014286900) (lf 12550791331) (lf 12550791331)) (node (lf 16040714443) (lf 1103492968507588616) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 7674755336560062316552) (lf 2056379) (lf 2056379)) (node (lf 119859652853771) (lf 999906881764573252) (lf 119859652853771) (lf 119859652853771))))) (node (node (node (node (lf 286739) (lf 126458467762187) (lf 936853181466984510) (lf 286739)) (node (lf 516143) (lf 1117002666804314164) (lf 516143) (lf 516143)) (node (lf 5839151171) (lf 1130514566540247052) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371))) (node (node (lf 112711552868493) (lf 1026930676673052744) (lf 112711552868493) (lf 112711552868493)) (node (lf 172627486793754) (lf 8634103147273783115830) (lf 172627486793754) (lf 172627486793754)) (node (lf 6913040483) (lf 1103512761596231716) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 1071938082556870676) (lf 3375413) (lf 3375413))) (node (node (lf 14563860617) (lf 15033958464) (lf 14563860617) (lf 14563860617)) (node (lf 6778593349) (lf 123158994157640) (lf 6778593349) (lf 6778593349)) (node (lf 66527500738633) (lf 1130517869235929162) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441009) (lf 882787995034877974) (lf 3441009) (lf 3441009))) (node (node (lf 3422871587) (lf 918836590108164140) (lf 3422871587) (lf 3422871587)) (node (lf 1486230763019452426) (lf 136354476015736) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023651) (lf 74771488571400) (lf 2023651) (lf 2023651)) (node (lf 15704342539) (lf 1071971067906097184) (lf 15704342539) (lf 15704342539)))) (node (node (node (lf 872488965) (lf 1278038) (lf 999913472794427462) (lf 872488965)) (node (lf 1466419) (lf 128657893703732) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 137998775877654) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 1695889) (lf 102266124582956) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 8412616119798322495546) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1103509463195516966) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 8191237155624174780436) (lf 3408193) (lf 3408193))) (node (node (lf 87421711769747) (lf 1786060) (lf 87421711769747) (lf 87421711769747)) (node (lf 47834058006599) (lf 123158725115976) (lf 47834058006599) (lf 47834058006599)) (node (lf 199018786078794) (lf 1130534363252768862) (lf 199018786078794) (lf 199018786078794)) (node (lf 3219847) (lf 8781587010278994346006) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565637) (lf 900814491930394668) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 136354475262072) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 7674593206973476683784) (lf 8121147447) (lf 8121147447)) (node (lf 100059182432267) (lf 8781695104366632828964) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 13221601413) (lf 1116987276057837612) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 981890284097372214) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 1130511268944838682) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 972878683977744396) (lf 3162391) (lf 3162391))) (node (node (lf 5570207763) (lf 1671220) (lf 5570207763) (lf 5570207763)) (node (lf 105015911309471) (lf 8634112156672061128762) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074083391570215076) (lf 1103489673596534846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 7231817313704694988822) (lf 3244363) (lf 3244363))) (node (node (lf 103914386186381) (lf 16644784248) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333745223) (lf 125358956970084) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960495) (lf 6124985639985762959368) (lf 7449960495) (lf 7449960495)) (node (lf 1277959) (lf 90164651393056) (lf 1277959) (lf 1277959))) (node (node (lf 127005875298467) (lf 123156846067756) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1103472077786349576) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 7969849198544423469064) (lf 206716307046488) (lf 206716307046488)) (node (lf 112162668757003) (lf 1044926379994955814) (lf 112162668757003) (lf 112162668757003)))) (node (node (node (lf 1188989884648439812) (lf 100066028142646) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015642742935) (lf 1035940076695896118) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269373646) (lf 138003608223776) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195173) (lf 8191291194421656813580) (lf 3195173) (lf 3195173))) (node (node (lf 10537312403) (lf 128655075131446) (lf 10537312403) (lf 10537312403)) (node (lf 140750441906360) (lf 1116998268757917760) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407143526567) (lf 1103509465208782916) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 828753600967917590) (lf 3375461) (lf 3375461))) (node (node (lf 6375596055) (lf 16644030584) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013061) (lf 128657491050582) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944145) (lf 7231799291609604079624) (lf 7449944145) (lf 7449944145)) (node (lf 12482723851) (lf 107756837699616) (lf 12482723851) (lf 12482723851))) (node (node (lf 128654538801314) (lf 119859250151476) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436465225) (lf 1103500665089097736) (lf 5436465225) (lf 5436465225)) (node (lf 2105589) (lf 8560226073697495678984) (lf 2105589) (lf 2105589)) (node (lf 119860189790219) (lf 118759604551750) (lf 119860189790219) (lf 119860189790219))))) (node (node (node (node (lf 1106053) (lf 128657893941354) (lf 8560226103384309628990) (lf 1106053)) (node (lf 7449600047) (lf 126457528238132) (lf 7449600047) (lf 7449600047)) (node (lf 119860928987282) (lf 1130534357749841932) (lf 119860928987282) (lf 119860928987282)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 112711552966797) (lf 109961632792648) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107355) (lf 1053942376819408950) (lf 12685107355) (lf 12685107355)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 828753600833699860) (lf 3522869) (lf 3522869))) (node (node (lf 14564139157) (lf 136352327729216) (lf 14564139157) (lf 14564139157)) (node (lf 125907840311491) (lf 112163608838216) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 1130534361910591562) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391859) (lf 8781532967083465801750) (lf 3391859) (lf 3391859))) (node (node (lf 15235063971) (lf 9150422824656682041388) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 1117021365079048298) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056403) (lf 999873890375434248) (lf 2056403) (lf 2056403)) (node (lf 1032203) (lf 828753601907441700) (lf 1032203) (lf 1032203)))) (node (node (node (lf 1409392645) (lf 15436316774) (lf 1044953867785797702) (lf 1409392645)) (node (lf 3959873587) (lf 1117021358502264884) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1130507970141470742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 909804095509102604) (lf 3326217) (lf 3326217))) (node (node (lf 1433759) (lf 11543429164) (lf 1433759) (lf 1433759)) (node (lf 69823350956087) (lf 1035940076964331578) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134550210374361710628) (lf 134702926594110) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178821) (lf 972858889278636052) (lf 3178821) (lf 3178821))) (node (node (lf 120407060603027) (lf 15705145450) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 1026930674659786824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234498250) (lf 5682227753418909384712) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3408255) (lf 8560289131788860375062) (lf 3408255) (lf 3408255))) (node (node (lf 125355399856260) (lf 119858310856748) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 1053967665586847844) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798679) (lf 855785093397463048) (lf 7986798679) (lf 7986798679)) (node (lf 13690634251) (lf 909828290939273254) (lf 13690634251) (lf 13690634251)))) (node (node (node (lf 7231862348606289805445) (lf 105563585773620) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11437512784544503578646) (lf 864791192469504054) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331868874) (lf 1130525562596212762) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293463) (lf 7969849200743446724620) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 15435874356) (lf 10403094675) (lf 10403094675)) (node (lf 864796144299262110) (lf 981894682815037504) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 747680004065984534) (lf 3211601) (lf 3211601))) (node (node (lf 103364630364300) (lf 15705309290) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729796874309) (lf 14631403646) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735119) (lf 666607516339306504) (lf 8523735119) (lf 8523735119)) (node (lf 102265050841099) (lf 91264163037216) (lf 102265050841099) (lf 102265050841099))) (node (node (lf 1035927981061849222) (lf 864791188308672564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 136904835801273) (lf 7674728314962298044424) (lf 136904835801273) (lf 136904835801273)) (node (lf 1053944574500093963) (lf 8781623047872106397734) (lf 1053944574500093963) (lf 1053944574500093963)))) (node (node (node (lf 13490069641) (lf 119859250954298) (lf 13490069641) (lf 13490069641)) (node (lf 9076653869361651925158) (lf 1026920777310191670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269275294) (lf 1130494776941264932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 675621310113693716) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 13691732026) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6644342851) (lf 1117012567241195584) (lf 6644342851) (lf 6644342851)) (node (lf 1071984270166999206) (lf 134703730999366) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539301) (lf 7969741119849947774998) (lf 3539301) (lf 3539301))) (node (node (lf 14966579355) (lf 1116987273641361452) (lf 14966579355) (lf 14966579355)) (node (lf 119310502109321) (lf 128657893703766) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317522337872) (lf 7969669054559328321544) (lf 202317522337872) (lf 202317522337872)) (node (lf 1671175) (lf 1044942872669356064) (lf 1671175) (lf 1671175))) (node (node (lf 1417261) (lf 900825483422728244) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 1103509461182251016) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007229) (lf 8560289124092278980616) (lf 2007229) (lf 2007229)) (node (lf 125358016593931) (lf 936859785516154954) (lf 125358016593931) (lf 125358016593931))))) (node (node (node (node (lf 1204359) (lf 1117019160485757030) (lf 972885277557702724) (lf 1204359)) (node (lf 12819226791) (lf 136347495612468) (lf 12819226791) (lf 12819226791)) (node (lf 729109) (lf 1130507970007253012) (lf 729109) (lf 729109)) (node (lf 3326211) (lf 7453160222693544607756) (lf 3326211) (lf 3326211))) (node (node (lf 253963) (lf 128656551936106) (lf 253963) (lf 253963)) (node (lf 12550824091) (lf 864793388808405050) (lf 12550824091) (lf 12550824091)) (node (lf 15772459235) (lf 1103492970520854566) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 101165002440724) (lf 3359035) (lf 3359035))) (node (node (lf 118759605059732) (lf 14631370824) (lf 118759605059732) (lf 118759605059732)) (node (lf 125907840311429) (lf 1053952271081717832) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 1103512764549021776) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375481) (lf 999881586957139990) (lf 3375481) (lf 3375481))) (node (node (lf 1466531) (lf 8633941012189639344172) (lf 1466531) (lf 1466531)) (node (lf 120410416439491) (lf 1053967672163516516) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 738665110377365512) (lf 1728691) (lf 1728691)) (node (lf 864785690750451723) (lf 936849888569327652) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 4630683653) (lf 94568469397548) (lf 8191327260602071187536) (lf 4630683653)) (node (lf 12550824099) (lf 837769592020877366) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 1103500666028621846) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 1071933684510359564) (lf 3260685) (lf 3260685))) (node (node (lf 9731940489) (lf 126455380754476) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705567) (lf 1116994970223034426) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474425509) (lf 16845832262) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227975) (lf 8191264177221939052564) (lf 3227975) (lf 3227975))) (node (node (lf 120409073868947) (lf 1835094) (lf 120409073868947) (lf 120409073868947)) (node (lf 1646665) (lf 9150639012831959007304) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 7231754255613330292744) (lf 15906676941) (lf 15906676941)) (node (lf 1105931) (lf 882806692369694746) (lf 1105931) (lf 1105931))) (node (node (lf 30239724199971) (lf 123159933452332) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886822541) (lf 1103463281693196296) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 936849886690279432) (lf 16712130743) (lf 16712130743)) (node (lf 8456142859) (lf 1044936279760633894) (lf 8456142859) (lf 8456142859)))) (node (node (node (lf 319495) (lf 10470015028) (lf 319495) (lf 319495)) (node (lf 105015777091751) (lf 1008916279908171830) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 137999849668640) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 8781532961585907662860) (lf 3244315) (lf 3244315))) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (node (lf 4362592289) (lf 112163071639616) (lf 4362592289) (lf 4362592289)) (node (lf 61029808136231) (lf 1130525565012131902) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 936831191234117654) (lf 3490133) (lf 3490133))) (node (node (lf 2214846491) (lf 128658162139236) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 15034056830) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994831) (lf 8191020976244990836744) (lf 131407411994831) (lf 131407411994831)) (node (lf 10470014987) (lf 107764488110112) (lf 10470014987) (lf 10470014987))) (node (node (lf 15772016813) (lf 119858981683252) (lf 15772016813) (lf 15772016813)) (node (lf 14027448523) (lf 1103489669972656136) (lf 14027448523) (lf 14027448523)) (node (lf 9187586568371679461560) (lf 936823494653034504) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 112163071459339) (lf 1071961177267748926) (lf 112163071459339) (lf 112163071459339)))) (node (node (node (lf 614411) (lf 900825489059938368) (lf 614411) (lf 614411)) (node (lf 12953526455) (lf 1026940574022533174) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490641) (lf 1103489671851704356) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 675621312663830548) (lf 3391789) (lf 3391789))) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 123158188245056) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 134704670638150) (lf 1908841) (lf 1908841)) (node (lf 3359083) (lf 936849887629803542) (lf 3359083) (lf 3359083))) (node (node (lf 999903581552459926) (lf 7379517379178834346028) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035209) (lf 125352782102614) (lf 128107132035209) (lf 128107132035209)) (node (lf 679987) (lf 828747002958528520) (lf 679987) (lf 679987)) (node (lf 1785991) (lf 118753161953312) (lf 1785991) (lf 1785991))) (node (node (lf 15906218149) (lf 1053947873035026484) (lf 15906218149) (lf 15906218149)) (node (lf 1008921229322191048) (lf 1103463281961631756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884563640414) (lf 666609712812425228) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 15033090059) (lf 1044949475108126800) (lf 15033090059) (lf 15033090059)))))))
set_option maxRecDepth 524288 in
private def p32830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad452a5191846609128c6c5e30bce46328c7c17505b546360f981f1004a02dc34e518b8a06419a86bc17321ad461e2f285e7230d46262f285e7005e00c46038c1f230f035c0a58146a30b08dc15d828ca307178c111918187c615a2399c7350e6642ea34fc233051a1a7c39a871f0b95431e05590c6a2ff0f8c05e517d87d211d28bdd16d05b545e61ec8c9ca2ef088c8bac5e30ad145ce06b90eea2e3064c0d8516b8bce45aa8b7c5e7050a0a0c169516d817215a28b5c2db04fe0b5a8b4c72b0b95459e0be8478a227086c2f385e303e207d40fb818b2225302e605802f0109459638e8676a2c715cc635515f8cce454e38e8630a27b017c8a95101a22e084488885e722be44f4880817921ae098462582d318be0b740af810d17aa016c879513d8bce178c03e8c4b02ea44f28b0c573194944068888c33222e457c10885e70bc6086c0f881f52202006c0108025032a317c8778c7702c2312c03e912117aa15cc2b880bf00f232941bf8cb0a2bf0f6c64e515d80ba029c89480fea2b7179421984791959456639a869ea2af02e416d4c0b8bca178c1d48c0b076633f2581c5e3160615445835155a16e172a8a9c03100d51a46348824499f3328426f8cf8a2a31cbc31d51279896137c6285125a0a21bba871c58121c61bba870d1270ced2b46321872d0c712b3e2f385e315a2152c567467387be4382310c3d707b633e230ec6c5014e188432646118ce619ec308861d0c5a1b0c892514f8c8e029a30bc0a70c86191c30886170c5a1afc892d12500dd453605383370c8e452e38e86bea29307f40f851478cf61ba4361514580be018464e5143831607d2870c5e50bc64382878c5ed0bd2179c2cc858d04f643c28a0c2f908660cf289fc5e508f144f634e913b843644e601281f4a26f086c0fa513581a21862899c06b000603da898c04721011a1e041822d0c761cbc343512f87be02f2896d129014d186630c80a6a2571c7432951298ca6449e38e86468c331864324468d8c3a1a32892c007066d448e396864ea2430174019911f80d6447605390d3a1a618b288dc21f00ce097c0e946618e12198288cc645014d444610f85e70bc6444288bc5e70bc6436410f9111833207d286cd111192232d40c6805f037607dc2f390d90142057410d82db05ae445612682dd2121186630c865501ed43668888c91196a06340dd81f70bce178c10d81f5004a43bc62d807d2226179c10d85e303ea008486c83c9219a02f40be8d2ea227083402f85e7014e435432382dd0c2e0b4c33b824d0389444688381fd037543968728672a21f059c07b510d8a2e06da848c22d21220712885c72d0ce5442613f82eea20f44040dd51058e5e1972880c5ed0bd6179c2f182090436440286cc1bb0bda17ac2f385e3015a4364881c209220306540fa50d98376179c05580ad05ae0b7486580af03ee17b42f485e50bc6023c06080bf0752348463982ef17fa345c86c825f00b601fc65a820d21a143fe1f28478a1fb1cb435d50fb8e5e1912368c6610e121b4287cc61121ef198c0c150c78bda17a42f390c6a1eb19cc3968662a1e7060405390d30cc543c617782d2a1df05d434e50eda1b2017c0c086630cce184430b86430ce618c405381c700e20cc468550eb8caa1c2433c50e981ee01ac873c64f21cb1cb431650e38e6a1c520ddc5e70bc606ea870c3b30751437e30e867aa1bb1cdc380c7310e01436e33d80a70c3a192a86bc5e70bca435a0ddc21b03e106ce0d9801b037543660ae85e70bca057c0b08c5b188e435e06e8148a1ab08b4053868521a71cb432150d1845a1a143088643014e0f3468550cf80960262866c3d91a15432e2f390c9815602b416d471180ce087c0c981d28c4b189438850c7815a0bbc16b45858bd616542c280470092133a862c5a90c02430e82985c8a157007401481b0a0af012483b469d8bce17940a442d58b52415a169c2d5016e0b4a314c6290d390676855869e8337066c0ce85a0a1830aac85246278c4e1ca285fd0b10c5718ac39950bd811a0f1a85dc5a90c0542a6854869ea173091c85bc721216b1cc4348462b8c561c7c2e650b38b6e0ccc21b50b18b6a180a857c6ad0d331cd434c50ad8e6642ae39a868e8e331c642c050a98e6a1c7a311c6230d36095a853c5e7054208fc0f746938e4a1a4a852c08d02ad428e2ca858720d9428610d81eca13f08640f7509d8a760e741e044098bfe15dc39987350e150ffe1ff80af0811426e2da82b704a9426600c80270645425e1508195212b086c0f75093a12637ac1a58de08bc3181c2f0509386c237bc1a78ddea12319cc3968684a11f0aa42fd436186c20d246f2508d8d82422e3848654a11302d4015508787ca0eb2842c3e90179177e2de85dea107009c079508180c60dfc03c507f8b46178283ec3e1080d41ee031837900f141e62f4848aa0eb11fc2fd447385fe41d2237c473017211ba83bc06301860dcc03c5075875e0f7c1d250738a86165c2c49071855a17ea837c5970b1241b615585faa0d708740f85069833207b2833c5cb096a419639086f18e621bc2831c5970b1241862a185faa0bf014c0ad505d81b603940aa505b87ea0ff405e50598b5213e427e84ff0a8e415e2e590558c02414e38f90518e6a1cca827c5af0b99153e2a6854f014d413611b82b10515412e0cc821903b1) (ReplayFast.packedGroup 6 0xfa469051eb85be21fa8f4c54f227d4766321872d0c5a016c2f185e703ea06548ec514980b6153c2f285e30bce137c23c80bb03ea34ae0c5855c982f153c2f28c1706a20d346958d2119230f8423d8474982f153c02d85e50bc6179c037802f006611e460b8c91017645228f3c251001d476e02d85e30bce327410e81f50316071a8dbc5e50a9e46da61bd0cd186d46de1f48478a22b09448ae4cf583164452672d11719c92a9e02d8d0b154e33d232fc3d30cbd450e1e5805b05f2450a8bac05b22870d3419b510189a61592874c5e30bce07d401085ed0bd6178c2f381f103ea02f40ca90e8a1e30f9c2b450ed844615a2874c0c10411434e2f385e3043a07d401485e507ce0eb2866c3e31a5f178c687c21d0ad1321610e81f4986f016c2f185e71a1e46e410e81f5069a32840ca8213190a30b6053803321a5301e6978433188d193632680a69607016c07c4ac585620602553c035068e01b2550c24d03a51fae8a986d88cbf0d4c30bc05b0c2d153e8dc854e8c43188468583d31a2d195632180a68a9f02e405b85e30ad2153a2a9c3d918a1153e2a981790a9e18ee31d8215042e325a31dccb5042633922a7c54f0c76057405b805b0bc6179c32a8c5b1a5e433403e80a70c861cb431681f5032a461c64846558a9e1954656863b18ae01f40ae80b9016e016c2f285e30bce07d4014818b075a34441eb855d09be341232ac55302f217b42f285e905d6195432f8c5f192e1b7e2fe86de8cbf450c32f46df85be2be232fc3dd02ba016c03e80a70c8e1c7433b85e90bda05e4175855d038a137c1268cd50cba01f458146558bd217b42a9817905d60f7431d815d016e178c2f38c4b189a31242fe82df03ea1fac0c58ac48c970eb401481f48aa7153c2a9863b02ba016c6168c33188601f48a18c0722ea311c10a855d09be30ea2aed0db038d153e2a9817b02fa30dc2cc858d04fa19742a9817b1866450c0be8c37042616642c6827d00b6153c0e391430c7630b403e8c3702ba17b42f482eb154e45d4623855d1589153e02d855302f605f461b863b185a01f42cc858d04fa057405c80b70bda17a42f1867b0dd2192c1758aa70a9e1b7a2a9c5530cbe2a8410982510caa18ec6244aa19542154c6304c6f816e15a2581c3dd158b085402d80a70c8e1c7433b81c70a92134c5814aa18aa62a84637865f0c76312403e815d017202dc2f191b707ba444a550c17d18c11c5e39887170b011f2e15a88de8cab057402d91bd0caa1c2433c90e88cbf154c62f465d8bca179c3e582b1056e2b12318c5e50bce293c57c82bb1541154e32e865f0aa603d405c80b70bc643c42b491008aa7016c8ed86670cd21c7438486310cee192403580050002057405c80b700b6178c10680a7038e154c2b490eca3b705740c0518780b6461a32ec15d0cba475432e863b0cbe312c06891b08cbb476c32e8c96a2eb02e405b9174a3cb454c344465d8c76312c32f815d016e178c2f381810cba19a415c87090d1607c48f1c1f70459477e01780828cbb034403e865ca3b717b42f482eb23bd197e16e865f23be476a038d11d00e1478602d91cf00d9450e05b85e30bce450a327d0f90c9d477e31d85e7049a0b4c1288c4d01a203d40bf815d00b617940c186670e3a18c432991dd01f211bc8ef8cd908f633742168cd4a3bf0d3466a51dd80b601c28edc2dd0bce197c12682d30c7605746258c9700fa0344158865d825219743978665030547668c38c76a3af134c2b6465f8cbe05748eac20d001d197e31d815d00b6312c03e80d1237a194c38e865f025545e602d911e8c7718ec0bb9179237232b28bcc63b02ea057405c80b700b617942f185e72372325c62f9179231a07d40fb8029075a328403f82df23a7083c86a518980b600d41af806ca30f00cc03551338c5a30be02d806a8c77435c0ba9133186e084c617863b0b3216340de827d00b617b42f482eb05be1f148c351338c7605748c48213001d43a605b85e30bce450c0e2400f80b6195c374867b038a003c00290e88caf016c31a8657226547461ee90cca1c343840e5518982ea057402d918918c201ac8e7c6310e3a290633381828f9717942f38a85056a290231dc63b02ea435c02d85ed0bd2179c6178c3704260bac16f91870f960aec3f55187a1ae30bc0ba8c3705be05dc6218c0702ba43540fb918c980f0f6461d463b82ea016c128918900d618b4317872d0e5e190c327863b041a05d40bb8cdf02ba016c6038c1f019203e42198cd498170f540534c0782ea05dc66f815d0172016c8c38c0700f6029c1ea83cf07b2302c66b50fb802a029c87d86128d731c7435c46c58d561b128e6d19b216e4642568cad1014d472e02681fd239306540d851c7a2be06028e2c1932235470e0289170a383016c041806d237f454c31e51bd81a203da348c7310d2146ee34e80d702b546e62f185e7234d46de2b48c72a36b1cdc8d9c7310d4146c602d8161030203dc8d7d12b0ccd46b68cd91ab846642e28d4c7230d61469e0cc821903e94696395919aa3470abc17551a18dd2186a8cfc0a721a7434c036519d8032010c0ad81468dbf15a462346278c4e1b7a8cdc5a90b951c8e3928722a333192c0535197989a435c61b51958bc617944a646dd8e621b728c9c233048d2a9e2f185e7154e178c8c982b105762c1a8c9c5e3152e)) (q (ReplayFast.packedGroup 6 0xf2c053463185be2bca310c4470915153e1f080bc810f2b4404341bb90c20adc438406f8c421974310854f0bca178c2f3806f22760522037c63101421884037854f00b6178c2f38c4b0376086c0fa81f705ae33d416d46318c424444318854f0bca178c2f386bf0c62188403785950b1a312c62890d3222e13f41ed84df0f16444a318c6210c6219762a785e7043e0b6c12f82d70bda17a417746318c62188410d85e50bce153c0a480250bc607d2318c621055e01bc6298c4b0c620f241eb91fc8c6301bc629807f22261886037854f0bca178c2f38621189a0524013863119ae0eb405d8c2c8c63188431891b9192d194e02d80a700b6191c38e8653154203da318c06f0c42465c318816118c118c6310806f189a17942f3854f0292035c60f913d0c5a1cb4321820d00fe016c05383c907aa18c2310d1b90bca1884037854f0cba43fc366465d841e01bc32e8c51193a435c654465d8c42178c2f2854f0bce197435fc149004e31dc1d6465d841e434c037805b18b6312c89383db0cba47dc17f8c4f068e480c308800b038d19760378c5b07b6449c62585e50b1a165427e880f194918868dc8621159e435c32e816d1875197635f86210c762b3c86b8c550d7e18ec3108acf21ae16642c6827d0cba0f5c553465da31a01fc02d81f70cba4352567c06f18a118868dc8620900b0b7c0c046218d7e18ec656862118ee311a310c6bf0c7632b42f285e70a9e05240128cbf08f21afc31d8cad21ae17942f3854f029200940638cbf0c42016c40280a70c8e1c743298b930d7e18ec65690d7100a18848c681f7159d20162c6859509fa01fc68b8c3d1a2233e42198804959f16342ca84fd00b6301c86a84df159e0ac45ca4cbf8bc6179c05d81f4995b16342ca84fd0c4201bc62d8c53189632b40b18c48995b137c03f806f2292315c2fe8968994b01bc02d85e30bce02ec0fa818b0aba071c3668611069a329235fc6bf1a5d32a68f38c3a98ab32848f38c3c988f01bc2a785e508f21b325c9cc3322b603e235fc54f0bca178c2f380bb172601bc1f486cd07c60f2405d8c5318aa314410786be988719240534c078bca179c2a78149018e435c03786cd188e301c6214ca5817601bc2a785e50bc6179c1f08b9318a931f6128861898ef179c05d85e30bca153c5c94c43a22a32d261bd0fd0c5930b6037854f0bca178c2f38c4d172744e40a446cd82da05c462190d718ad1afe2f1910100b601fc30e91428ce7441435e406f80de1b3435f463188f2337a234c65d0c6101be234806f0d9a474455383db0ce63412553c5ed0bca17a467282eb18e60b7c48646cd88d21a161e48d2e88d311a434286bfa22e17942f189510a962532342c06f08d2088c8c1854f0bce0b6c12682d705ba016c2f191b9037607d465281f7031608348484469a37211a2322c003185d11a62348cd508d232742348c1700fa016c35f863b0bca1914685855112a1191605386430e5a1a142f185e7172a1574126818b0cba478c0f944698b1a1afc2ca84fd0bca178c900806f0d7e30b42c6859509fa305c03e805b0c76029c32487090dce17943228cb50d9a47a42348cac8d9b02ec8ec46458d7e305c31d858d0b2a13f42f285e3172601bc616807d00b6029c322872f0d9a190c396862d0bca2a9c2398d1705f20e3a616c58d0b2a13f42f285e3194a2e4c6904c1782d2057c63046bfa19a01bc2f185e7194a3364109821d03ea07c40b4818b03ee1afa037c06f079a0f4490291b71a151afe03e805b014e191c38e867721aa0714126865c80df1afc03785731a151afe037854f0bce1afc11182db182e097c65f4c17a2ee01f41f48c9d1a0a05ac88946bfa37201bc697807d00b6178c05d83e91952327466a8213014e191c38e86772202476a037c06f0d7e44442b990d88d7f46e4037807d00b618ec35f8c17014d1afe1a686430e5a1aee31691dc80df01bc2f190ed00de47bc2a785e519d21aec107820d192d1aee037807d00b6178c05390d3043a475c35f406fa37201bc35d8c1782d247d235dc06f0d7618ec10890d88d7717ac2f685e30176179c1f6806f03e207d40ca8209005201f402d80a70c861cb431686bb07d615cc60b46bb8bca178c1d583b50ae62a9a037c0bb0a9e016c2f383e900de02840b58ca9195a0b5c16d82dd049a02ec2f185e703ea07c40c581f7212101be2f380bb185a0f9c1a6807d00b6178c0fa8195186e08346508c77006601bc316872d0d7647fa61bc5e30176179c2a782d705ba07c40fb805b21a930b61f380bb069a01f402d85e30bce07d40ca8c37192e31f41068c2c986f01f402d85e3041e30dc0534d01814e481c3224ce988f232a2658d1af030d32a60b4816b19bd30de88086bf8c8e1c7435f914322ea30dc66b4b95a1c2029a339c5e50792153c23a81270bda178c3108cfd075219cc239847b07ee055c6748d0106ba2232234c5fd08d22e54213833309aa32a4594837b1961481e39786cca40b0f3c682520380b6029c321872d0c5a01bc002855c88d317f42345201992e33945c9c4df172a152c5c951ffa202450a8fcc05b23f130de0b4807d05f230da8fed17719c944a6053912901f147ee05386430c8e1cb438e862d0d7e47e60368007066947de2f285e3075947d62b98ce4a3e70d641f851ef8bc647ba8f8c3e923df08842b451ed87c2) (ReplayFast.packedGroup 6 0x127c2644d05859602f267cc17d19ad33d6179833499d303540824ac382f201945614ce38306337e0428cdda2a2199266cc3e918d1335e111908499ab129427c4cd186c6473c8ee4cbf84660a2a65cd191033a0a2a65ac0c3210132b673084d91cd532a60178c2e994b00a40db4ca188ba11e2103c207040a17ea64ec4d30a450b9617285fa992f09341434c77886603fa639c65521ed31be23d840695f708ac57d4c69844615aa630c0210361317e8a9806c98af187c3474c5589b2313e1798336989b088c16b4c498a7617ea623c4c5064916063728580987b03440af863d0c7218fc89584690cd203dc0968181049a0a2416e82d09877020c5cacb950c7930ce8a991dc985b03041dd809c983f1acc170430386060c042d04c0b985e439c5fe4c0784460b625cad153185d1a1e01c81f90d0d2c0e0fb86a88e6b175c2914731a28e0cda329c0670ca51cbe00e90828d0f01ec343408780f6021a2aec05f0ab91cb602f8b948d3f16bc34f465f80fe197a308c0610c211c960b091208e3b0f548a0471b80f6470238cc4ff21251c562f390968dbf058436f471382c22c0a384c16123a91c161e691748dff01ec8ef46fd80a206c21b0c36306c101b602d806c838b017c0e2412b80fa04aa096c07d02590ce60308338866f018419b408380f6020a19ac06106690cf6030833c8677018419d41c980be07220e3c05f038d072e02f81ca81ff017407f40f980ba03e207dc05d01f503f602e80fc81ef017407b438f80fe0e3a042c07b0109022603d8088872301fc1c846f38e4a1c62371c7250dc51b1e39286c68d371c9434d46ed8e4a1bca33fc7310cfd185638e86148d971c7437e46558e5a1952307c72d0c1d1ad639686ca8d671ad435946a78d6a1a9a34bc6b50d2d1a0e35a86828dcb1bb437246fb8e261c1237cc7130df51b2638986c88deb1c4c37a461f8e6a187a375c7350dfd1ba639a86f88d571aac37546db8d561b6a338c6e90ce119a638486688c271cbc309466f8e5e19ba2c0c71b0b01187e38a8580802b187c00a461b8c36005230ac6150029184e30980148c1f183c00a406b80b601aa5fec0d117f30174887412982be04a22f0c5a30bc1177e2d185de8997169426541d380ce074a0ecc06703b1075e03381d683ab019c0ea42a18bce0a822ecc5a30bb111662f2845888b7179422d445d8bca117222bc5e508ad041603281048993169426444d18b4a1342266c5a50999133e2d284ce8a6f178c29b407980c601e22edc5a30bb517762d185dc97eb030c8984bf180ce412a5f6c06f17f92fa60378bf497cb01bc5f84be180de2fb25eec06f17d12f660378be497ab01bc5f04bd180de2f525e6c06f17a12f260378bcc978b01bc5e24bc180de2f025dec06f17792e4e0378bc895e701bc5ee4ad180de2fe2561c22322fd2a9e29f85fa80d7471c035480f83ee06c2094c07d019604a2373c4ab00551b4e1dd84028d9b18342fd46818e261a02354c20f05be08b2350c60b05524182342c16900be09448de4643954e190c39686630456061a176c6e90d510b9e17685f305cd196e35586d288d31cb432d41cda1b60732053c4691972029c23485990b1a435c13c85e90bda1b3233dc07b03f200e4041465d802a468433d4469a372029c86b812700de11a48cb8bdd19ae1a84089811919ba318460f8c97041a01bc5ee81610d0a197466c90770842334232ec07f0cba43e43214469814e435c23446df819203da35fc06f17b11a8602285ed0bca179c8ce468580ba017c61940a7a372029a318c029064d154e0c981b688cb064c0da41f1815602bc23c40a783e2312c02f8c5300fe313410791950bc6179c624816305be029c3188c5b07ae43540fb85491a5607ca053c1f1189a312c1078c4918a601fc0b1805f18ae154c05386430e5a198c16f8187189107c60f88cd708ca1afc0378bdd0d421a1235fcce50ae2338a350c0c300c617b42f585e30bce0dfc89880790036010c10481f28d0b33942b98cd888cb325c31884648cef08742b6464980c6011c03c463187d2178c637913e88cb4334630815f00fa017c1068cdf07aa029c32487090dce151c2f485e50bce12245618b9108ca16cc30087370e621a841458233144507c60f8868502f611a62cc858d04fa17a42f682eb08d107c62f485ed05d618c4107816900fa179435f8ca118d20b7c33b8d1108f20f240f846779a2e179433b46bf8c62179434286bf18e611e41f091628d7f083c2f286bf08f232d41f091608d7f0b7c0b4807d0bca1afc1eb847903e3017c2f185e7017607c40fb90d48d7f0b7c0b4807d0bca11e402f85e30bce02ec8f681f103ee4342342c5e90bda0bac31886850bd217b417585990b1a203a342c06f0bca2ff45e686df17e919de2fe8af88c8f17b42f585e30bce440c0f846318bce08742f181f103ee083c0b4807d0c623284634805f05be1a1486a46318bc608748b685eb0bda178c10e85e703e207d40ca8209031600840fb820f02d201f4342863107d202f405f8ad08c6317a42f682eb041e05a403e85e515a202fc05e83e309124514323863118bd191e03e8169041e1afc323871d0cee178c88081c695a301bc5ea8bcd00be0b7c86a4acf817231ba553c3cf014d203e40784691543043413e480f8bda16642c685e904ee1b3617484688d7f19746058d1a8cbb))) (q (q (ReplayFast.packedGroup 6 0x63421a8d6309be085421884fd0b824c0c6a982510e82073221ac063177e019408e8bc108fa11ec6ad92f5067e4bec97885fb0046005c19284bd06460d041a583cd089210ec6a48d51016602a400f8021086a0ccc2189305082e113c1e18201256607b221ac54700c6019c6a780651a9201643a38807261a0b544044431903e200c2188435084a189c2e4530580c62efc5e084e90b424c1413f825b1aa60b7c3b853218d82452c845914f001203e26ebc3451bad4c7e24e84caa63b1494291849d099d4c6e10991e6a633131489844fba16a092a27bc4fb0b1e13da98bcfed068e3f8a623c023002e311a98ac00d06794c4e00f8017029a03ca96ac4c525a92e560178b9501094c462d485fea61f0e7429b530d84a2084c896530b8a86025c1e35309856a42ea983c2a705ad494e0b39252a60b007c010824305460a1a981c0b301620b8c16c53018d221c828d5d1ab0b9d4bfe0d484ba9b7b018c03d807f0e8a34f41da8dbca5fb018c6dd834b1b894bee0318d610696355a870c013000a438297cc06500c635ec1a58d70a5ef018c6cc834b1b1d4b7615392dca167103485952f5a5ea0d341ac8ea8a5eb018c6ab83411aa94bce1a683591fc14bc6011801709860c920e1d1870c5a070c32a52ef854a0b4287bc2f321ed4bb6033806306920d8c6d552eba42a4ba693b8244a5cf01940318df11af210b46f152e5885a1df26e8c06500c635e41288dd0a32f179c8cb52e38aa217fa970c6b30e794b7e00b80210a7e150c0dc5219855a486296ec13902a94b6e199877ca5b3019c96bc49d09f14b5600b8021036d4b4e05a80a9080d4b4600d81d2a3f318cc360834d23f14b3e299853509e50b160b182c4a59b08342ae46118c22071a965c1f503de08e4964c2a505414b1e179834306694b160c692c3842a071a960c337014a071a62fc3f118be1b6295fc55f094a13ca95ec0af015a15b295dc3b525730bfc1d252b78422453a95ac45102914ace04c92b1854e17ea957c05d02de4662956c3070b414aae0298326a41f052c90752a9817e01e2953c3fb09114a96156815702b6035c0a452a3824e0e3422d46eb8dd61a3a950c06500c6047294fc06701794a7639086f109654a6e2f382a30bf54a662d585c8a11f182c84752978afa092294ac30f2527124425950b78a164a4c37a84b50af215f42e590b704914a4e34a8727049215ec2e552918b521722947c5f902ae0554025809ca51b0e741e25285893a4a128fec4cb099201548fe52038a9612449018528a5170c5418e802aa5130adc1704feb9fd6371c1a38ff4a50f36947d983471f691c3e376870ea50b145c264528388921772940c3f7091549fe8288600a4fb091c93dc6970e56173293cc5a50a8217ea93bc6f50d2949d61188246a4e70aec16a5271892212d2937c515036d139627285a0a2430f4c89046238c461ce2936c2570c521caa38dc02f0e3549ae3798738a4d30864933c19903a9499687380f6a4c7013c04e5261833e06842d0525f8326075292ed201055a026a92dc4770156101292cc05f031a183a92bc3d705f2137c19e525589be0cea929c0d12251494603f83d50ca9493e1098171229d49360ba829d0281492e29381eea49316c43005247832a07b2922ce53006e3a8a399c7330e3d490e28584bb248341942e544b9892212e23fac30f0fe948fe8b6852aa47b436419a523b879a0d3486c833aa473059c068812ca46f46fc0415235843602f2919c21f03a548c606480d11bf948be0718148a45b184c317512980ba44a2915c4c5036d48a602a802aa44f129c912c5c10b41488e05780ad0ad148861ed84d5066d487e0b980dd020944b60b0912d01f948760ba829d04360b4290dc29d214142fe15d90bea433025c0ad521791b6142c46a45e18892178290ac48f0969484e2248486a42318242fd520f81ae0502906c54b0c01482e10d82d8a4130fa42b55205850a1772901c4b306531bb43814321864200741945201818202728ffc04f076a47f617f8322a3eb17642c784caa3db0ad414751e9812e04e40ac51e38b52127c1ce84570a6e151c22f85fea3bf08c415b8256a3b7166c26584c900aa0c0419151d988be42ea8ebc54b0a59475624f8536a3a30e7422b51c7827211628e0c4a3005546f62d485cca36f086c16b51af8e4217328d0c5a5154d467625184a10055465e15285faa31f46a41705183822e05528bfc233052145de0ca81eea2eb01fc8b1516d8e461c0a8b1c4910a5d458610d829d231d456e02f86c32296437c005d14f0016071a8a4c07f07ae19528a3c019036133760c08cdd01054506027809aa2770ea41d682ff078d44c602881b6a24f454435e512185f20d4c870511580ba10cc38e908d01fd444e01b805d01061b7c888d1230c710b1610782df0589443e2d281b6a207129429b5101841e0b7c87cd19905da0b1287bc035068e438619b90d9986e01b286bc043013543460b980dd028143362a183c4a12f02bc0568c69094a15a2849c447090941ee024907a80d70b7c0b1806aa12305b412880f6a10b00ec0415083828205140728456a103011c1c080788cbb19740e3507786f61cd2830c03300d91b9e25686e6a09719c430d4e6b86060c8a730c3e106fa101a697c18d230e34ae87281c49a430f3c32a4d1b80ca05e405e4d1780da34468df80849a17) (ReplayFast.packedGroup 6 0x10c603184311aad39ce1b18fec86ab018c0e6871906aa0d246f74c97992e407c1b39020992f0d741af9036972b0d1c1a98351205107361a881cc8dfb01940318d7708ff10cc3fe435580c61c646f941cd869a0d4c820406f86aa07343c18b9508fe122c0e68783172a0d5464b806f06a20d1c03380650dfa3dcc7f28f131f8a0584384820d23ce0934981900c9cb30cfc21a4c3b805e30ea037c33f068e0d4472c847f00de122a72ccde319d901be037833f016a02cc05480210bf63e6c2014c97839a1e0c5ca835508fe122c1aa8b95192e1bf480f8035185e019478e8f7f02c2019c7e580b3016218cc334818705ba1c2416f824d05b2404264bcb9500ca018c64b81229b3b02d40548d9c992f0d541ae8783039a2e5423f833f0dfa3dbc0328f0f02c2339c0338fc3015202d4201806f0e120934128900b192e0b7417181870bf6199c1de91531952396264bcce7015202d4201806f016602c401082d1052649ea37ec0a9067e02d42018783039a2e541aa847f00de378c1dc85fb0dfa325c1568d9f8ec608ac3b84c97839a1d3600f801701e51d0e0fc8c3a8dfb007c00b82ab01e511fe19f80b50152019c032805900421bf41a6834706a60d443a1847f204e40fc79890472632100c7d58f91077600cc0b083311ce511fe30580b30162019423f8f891e521c24126825105b240523a1cfd308fe3f4237ec0670e861bf47e6847f1d291d0e7f78ff106c611fc7f646fd841a1bf4303860b0e863dfc64b87088e870d9c3a1816d23cd1d0e30387951d721e4237ec0651e3a3c7c1b1847f1e350d565ca8783039a019403180210dfa1c643a68de11d2a377c6b88de506aa374c98c8d9f031a122c30586071b1e3ea41f787429f531e543c8857305a91d36031871900423ea46f58df306820f346ec93191b46122c03380631b6206340328d77016602c402c860b0c0e36540b0820d0e86373c16c824d038a45948a7874b0e9a15cc8624743841a058402c825105be07143a190da9f53018c38c806700ca0d246d78d75085a122c30586071b261e543c880590b52466c38f90510bfe180c1ed82df0e864c3275cc73323351bf65ca806500c6048c19f80b501521bf42014ded854a05026e1cde50686377237ec783039a2e546e18ded1d721bf2198c20d031a07e40438083066218f48b281c69d73018c5f78be306862f7a37ec6fd08fe3ea419f80b300c6008475c8de11b2a37641a28df3227e49ee7cd85faa27f018c05980b10bf24c74142877104560b7c3b18dcf054a0a0c1684eb98dfa3ea419f80631d72363c6e9835b1bca44fc98e907500c602cc058828505061dc411582df0ec64bbc6e5513f816600847cdc5430a7607ba75cc06500c60d0c9728d6e8dfb3ea400f801700424b7c37e910f20ea0ab40794ded839a1e0c5ca8dc307720cfc6f18fa920ea007c00b8ded054e03ca6f6c1cd0f062e546e183af07760ee419f8de31bda11fc7d4929b1f363ae27d4c0b5016244fa7cdc021211e1bf275cceb90552082275cc0b3004207b26fbd15524e937b66f690750166007c00b802101e60ab40f64ded816602c42f382d7014d378e01180170b4a0c926e1c33f016a02a403180211be2378c9738349069e0d0c6f68df71bb64c6424385f10be6182c3f08403077608ac10487a29b3b0ee42014b958f0607340318b951b3a11ec6e14d9d972a07340318d9d1b87045c6e14d9d839a1e0c5ca8eb91f520cfc033806500c611f47cd8341022e1afc6d28d6d17ae36e46c48ecb0bf64c4c6bf80d1041a0d040318db9067e36f40338da51b8a311c6ce818d00ca35b40b083cd22520ccc2ae4fe7816600847f381ef0a7214927f3c5410a493e6e5ca80631f3607327e4c13904720a827d4c06306963e6e08b8dbe9d732e540e68063022e36ea5cac783039a3ae45ca4ec3816a02a41d884029d730d1c1ac830b1d8611ec75c4ec3822e4c5a5cac06f0f06073419f806700ca01640118017172a11ec23e8ec3022e3ea41928ecb0b4a17ec9898bc11fda3bfc7a18fb906a601f40688fff188e3e7c019818d230e18b4891860f06561c4a5e0c33f00ca0d341b28efd1fe605846238bc11f353ea69798fe29f4f49ec8c94ecb8046005c192853f06453b0e08b8f63069a3d8275fcf6f069a3dc25cacb951d73045c7f84b95867e0d3475c8b95022e3f9a728c4030a7e14925cac023002e0c8c1dd8117172a394275cc1171ff93abe19f85249d571c8485a92749d2b019c7e592ed1f913a4e7d483631f4d354e6a9836306ca40da6a9d02d06ce40c20e6c1cd00c6355c6a98eb506ca3aec97a80651cfe0cfc7458161188e2f047484d5fa5ea0cfc6aec023002e0c8a6a9c063039a3ae403288038e821b3e19f92d2839b0cfc05a80a9039a0d341a983510d9e3b247628c6f1d951b3e3c1833f039a0d1c1a680650d9e200c7408eab1d1a05846238e931783473c8c3481f8cd2060a401c06500c61d0623d811c8d9f3b0c7578435075e3afc1e982f9071e1b3c6239153230e3a5221ac0b50152100a17ec06300ce08346a742fb89be08548a7914b067a004417e82fb22ba094c12785c90c3e1c7a218cd5d0692356a0e6c0631a96018c0338d4f1abe01946a48bbf1aa22f0419f80590046005c0b0811d08761e0c23d847d0892356c97a92fb079a0d2c1a08325188e4bc425e8d4d0bf6)) (q (ReplayFast.packedGroup 6 0x2120c8c06f01d24a8421d87830892064403780630f06363c0328d7102c203240338dab00b2060c333912b0dbe42441268fab1b95064603780631b761e0c6c781c30c4e2f8c5ec833f091217ec22f836b1d9613fc6e9806f007e018c0328d7102c203240338dab00b2060c333912b0dbe1034186824f04a610dc37086e50e2e1ca40c885cf0e961852313c06300ca35c40b080c900ce36ac05980b100b2060c33386652256441436f9091049a372c17182d105120a540948d8083871e0c03780e903864a84224836b80c6379428887908663019408e41c380de018c03280e9023a13fc03183ed1b7610ec2eb836b0d921c9c2e7879080df0cfc05a80a900de101c19881c300c6189c6dd8db9068236fa313c1c30662189a3d1c0631b1a364c1a08d8e8e9b018c3a68dd31bbe0d5c6f2474d8ffa37741a08dee8c4f189c3fd4355868236ba102cd43068234fa037c33106aa01bc1028063022e352a355c45f0d550816037833100c63622037c7a30662070c1aa806f067e018c10286bf17ae35446dd8db906820bcc6df87e1178234f437e81510e992f063208809807602123f0c0631b7601946b6843307b202d405986c5067a134c26f856b1b8d0816198835500c6081408b8d568dfb12042fd80b501520ef4201420580de117c1aa81c306621f84102833f00ca018c3138d551a920d142198d610dfa1aaa403c059041a1932233c3d908be02d405980630d8a0cf426984df08ce15ac6fc480180ca018c6b783411ae91ff61a58dd68fc3070c19883550fc201bc3f982050bf6120408b87fb80c64bd46ad47f380ca018c2f28bc508661fea3f0c063022e2efa355c5f10d56122237ec0630b46175c3038ddd15a20c3c4008aa70fe5119e05a80a90be21224201853f0a390bf619f806500c62f145e18d6f06820d146ba8d7b0902175c233420580ca018c17e8205022e352217ec063068a045c6aa420588660f640b280630dfa08143f085f70bda17e40318059002e00842eb81171a660bf40d8807b211e310c143908b049a03f2102c017004208140d846fd8bf20cfc37e80630fc3045c6b047a386620d5403380631b4a045c6a7477f80c6019c5e98bd108cf1aac2fd433188ce00d4198835500de1dfc0b287248eff3a2c08b8f608e1309443844725a39e30ba37ec5d726391aae05a80a91ca1190e0fc808288cf070c1988fe106aa045c754433180de0d540e183471e62019477d81171cf9070e19f8023002e0c8c0e18355022e0cc21b1c06500c605940b78d66866301bc1b184671e620f640328e81077637ec73b816500ca018c6a4802f06a63a140338e7b00b2005c010820d0662021c73c81f7098a06d2233c06f06c60f640328063069a0d2c6a48d610866190c03186ab098a119c6a646ab80f601fc69983b51ab1119e03180671a9e063417e80651a9205bc02c864d0d56119c2ae80b50166018c26985510ad6358a321c363069a070c1a580631ac20d542eb8eae86c701bc1b186fd1d6a018c6ab83651d760cfc7458d5f00ca39fc0318d570e4a05bc02c86431c160ed475992510c5a311c8c38e908c87019473f80631aae1c940b783cf00b201ec0178643010d1d260c681c48e4b019c1068e988dfb070c313c11706a9174e2a884e088ff189c2e744318aa20adc924436383860d54037833f022e008c00b8e8b06c60c8a1b3c0b1003e0524153814286c7018c6ab80651cfe05bc1dd8e0b005e338a0e1c2fb03860cfc011801706460ebc6ce80630d7e378c1aa806f08be4b4c24085fb2626116c3bf42fb80c6019408d41c380c601bc19f806700ca01641b183d905f636fc77f8fb906a605bc2198fff188e3e7c7b18033185e18b487e912301fa1c4c004801103860cf217dc06f06c60f64031835508be019c032834d06964bf46d28d6d1b7a05bc2198d8906ce12242e9843b00b24c3440382fb10110d9e031806508fe35b21b1cfed00c636ec5e08f6086ab01bc22f806700ca018c010836708620d8c3a483d906aa1c946f58d771b6208341a084331bb21d1c98c92af1b46437c0c681c5049a09446e786fd1f56120a392c74908be109c392474980c6117c0328de11ae210a4392c4850ff90d8e03287a30e4a0d8c7cd8f1a8e4b354c74a845f00ca00848168f1d06b20f3c106901f26323a4c2428f7f0e921c923d1c06506a20d347988f2886cf01bc19f80b50152019402c80210fc21b3c1b3834706a60d443d18e9b1d063c4c79993191dd6100c7708033077605941988e229d3701bc79883668f47117c05a80a900ce019474d8ef71f8a3f547c884330f450d9e03787e10d9e117c19f80b50152019c0328f191f963a64779835d06ce10a47c88fc30f463f3a78cc06f0fc20cfc05a80a900ca01640108fcd1e3a39fc1ae8367041a3c3c790931908063b9c76e83af0066059478c8c2f24a218b23d1c7a308053f3610687e100de05bc367845f001e479c1268f9b1f993f4685c85ca9f9b40442438fab816602c430582d88c8b083432a91290c5a191217dc2fb21891f8603780630fc237840328f311aed1f863f0806e9f530d3c1ad8dd28fc3019403187e11ae23e6e214877c8fc3109c3be47a3816a02cc05880211bc6367498c83bb04121e8c3f090e90bf51f86305822b0fc13e462f984869e6310cc3be443188623cc475b83631d693cc61a8834d1d81) (q (ReplayFast.packedGroup 6 0x34f2196c1610e8e34da00ac33f079a032405a80b300c601646c892f700fe0be46238d85007a063400a86c50cb6495c19e83911b36134c293856c8657437c0e341bf80ce018c02c832b065a36bc0df8d92865b0cac01b806700c60cb46c3816119c50cb60318059037e0834196816f1b2e11ec3c1432d80b200dc03d80c9065a0d9e8a88084837f00dc03d80c902c206fc042432b81920cfc033806300b20cac3698d411a7234ec03f83d305f205841068c6106590cae0318d9302c2018c6f3807f00ce36bc06480590d55050e100833f0046005c0a18322837f18f48a8912b065a03e4052832b037d050e39f8201076a0cfc313800b032201bc07480b100c6007c2338d931a720f3497b86cf02de059c6cb8d7d08a60d9c0ad81428d9f00dc03180671b0e083402c808703f24b546c2446784020ed4005806f01920644033806300b205842338d3b0d57083469e461388a6050a233c16100de081601b8ce28403002c401806f0322081410086cf0e8a184c064847b08ce00fc72c816100c60ecc35583d919c6351a355c1610192019c0318ce31a76350c6a3446782c2019c0318da91bb60834233461381920cfc03380631b0e0834969847b1b2e05bc233c3d9086644a2100c1911006002c102874500de0324100861307a60324033806300b2119c6c38d8b041a05b463e446782c2032419f806700c601643558da705be083c23346ab82c2032405a80a900b2083430c877f086631bc6e8461380ce018c02c8d911b5a37340b0820d05be119e3a1818684030644401800b040a1d1403780c90166019c0318059004208046c88dad1baa0584179803f041a0cb488291510c2606346d08467243607b46c182892471119e0fb81fd01063502100c2fb0e9a0644401800b040a01bc05980b100c601641e982f908ce0b8c35586e50fea0b4412682010ca21b7c5fe8d7c8403481c1c885270166008410081ee8feb17dc2f985f90152005c15292b28d5717e43a280c9067e02d4054806700c60f14200847b0d5636a46ed820d086636343bfc16122511aae2fc83c50162007c00b80210fea1aac1b3829508ae05042cd82ad0eb706c426746ab81d2054c3ad446783220bec3a68803001608143a2806f067e3524969874d0e8a018c23d84810892119c0b0816f1b2d119e6a585fb05f20f4c19f80631a7e0d142338d990d56365a233c06700c6119c3bf8db488cf0be41e9806300b206fc4038d470866119a69fc06700c601646d48d8d037e34fa6a5c0630bea16945ef83c50fe935261e980c9067e019c03186cf08f61bf45f98bd31a8705bc2198d37841a44a23a6c0b3016245ac0534745816a018c011807f0e8a47dc5ee47458e9a0a5c03f833f016a02a4031874507662f9c37e84068e9b0a5c03f807b067e02d4054806317762ef46a08ec3080e0cbe24085fa852f01f403d80b30162018c00f8021065e34dc14b81ed055a0502197c07d00fe02a403180170dca49741d98d82865b19441979118840b0644005806310060bec3a685d7067e0cb41028fe723964c723d1c24d24390cb60c8800b065a08343d1816100de032402c807b1a7b060c3a1c6670cc644ac32a832f865e03e21aad08d06790cb6033806306aa36a2005c803032201bc19f8347065a002c3a180670da63d540648d3c8e87002c0c88353068e01bc01880671a863d6c7aa8e3325aa1d0c7a64d4380160cb4401819100de0cfc06480b5015244f431691230fc2350c6378e3c9a8744f431791510062021269ec0b5015244f431691230fc231bc7ba400b832201bc02c800b02c20cb40c8834700de00c440180c9067e019c969847b1a7a193c3f086d31f8d34f6401847b02c201bc064819100ce34f47e3864f0fc134f6401847b02c201bc0648191067e019c011801706460ebc6718e431c8e0f4c17c87e10ca23186903838e865b06440378c610659002e0b080c9227a083431691532246442c3898333065e002a630c0310e490cb619f8347069a0d4c01880c900ce016475f8f591f1a318471c807b25aa3d440c6832d230e0cac9164c6198c24b547a84c6180ce3d640188059031a35741da8f8700fe0be4916913c865b063403d91870c5a448c885925901f20cb405081c69783105c2d0480380de1fee07492a0837f00dc03d80c902c2021431e86392256185432a81bf01ed1b4e05a80a90da51f860b7874b886603e2313c023002e0ebc191435f8c4e0d641af90308c4f40741b29020861b0d7c673419180de189c0c880651dba032407480671eae44f4316912321223dac317866f22a200c419f874b1efa1f847b7830d010a38d48e58f4f24b201fc3a283b31ef51f86011801706460eec0428e348e97019c7ab833f016602a4011801700420fb41ac83651d7e3e0c62383251e9e12bc0c68085035638d40fb809903da486c370c2a702a9189e037819100620cfc03380650dc2189c0b08ef31e360d641b2913d1e1e3c8431786330cde19a40c4806500ce3bcc0118017188e0c9477384af031a08ac0d54729a27a083488e42fb80de03a417d472582c21c92372c0b10152007c00b814f1bda0262370c62702c201940b28f1f00de018c07488028c4f064403780310e4910de00b8c608323018c03780651ae203240c88d8f02c203e4895866700c601946b8836b82c2060a129c0c9049f193c07c41c3806e) (ReplayFast.packedGroup 6 0x37ae0d182449bd3105409f84589bcf0f7c1d34de38bce08e49134c1f983e1cf26edc23126010ca628683289baf0c140729089075937562de84fc8c9702b4057864a9ba3173c39090b52326091c1188a4686c30d842e64dcd875a0f7c1e34dc78a16143459f4d73855235ca6dec7030dda4a4a3f8c00b0fe136d615b8d5e9b674c742684db1804a009c0fa80bb075936be05b80b90c9536b606180789b57049c8bf4da9804a05226d3c2310491368e18c930a9b43168c30385fa9b3b16d415b86009b3704c40ab4d99860e0eb26cbc3ed0aed06760ce8cbe9b270ad48cd90a9197d364618382ff099106860d081950995363e2828d8d89f6356e6ad8738963f10fc2218b1e9b17141494c4d87a15a18026c2c3192509360e2a885052189360698085ce9afb1c842e74d7b8e021c36386857689f716c4971436189f61c82194c49106524a520e6c1cd06c135e61578eb89aef143c75c4d75803a06da37ec6fd024535ce2d192109adf45fc0ce919086530ca42974d6d8e6617326b5c195099d35a618c84ce9acf152c8624d658d2e091a6b1ceab209d358637d873b0c01357e8c7904e9abb0c7c0d784ce9ab71c8c8cd4d598aa249226abc31f078d355602e912c9aa746cc8264d4f8a1622526a6c11f06ee046a6a5d16d23ad352628692949a8f13f428f4d43a36a180269fc55124e5279e2d485af13cd34f628092ea9a77179c9594d398b6a42fa69bc17b0209140e29d91e28153140c05445d38b62174a69ac05f249d34be1f0925a992f05bc88a46ab87da1aaa3fec3530ff92e565ca8c9699d305ac0964ce387b6495266bc0370105316e15391e88e3b018438e429782ee0a5a309c1770c25314e280921498a30adc8584c0782fa301a625c0c124b91b7e02e86de967b01f403f8c5318a246e462590d318b616542c68b3c828f17942f38147004e178c0a280b9075a05d405347f38162018c5ec85e5016a1fcc23c8be898fb14e48ea446782ee119a637c0432551318610c906897732ee404e801b003a07bc05d83a6988f137c3084c398272116a5e2c07d22fd2ee605680af03de00a41d34bb187d22d0610e80bc967b137c27e878a96730a741754925835207ea403c0e90495200e0c981d2900308e413b47f5804a00640db474da3f60004006923c8e8f064c0eb4745893e14e42654743a1ce01b2394c04722e11c6617983388dfb33a409246e587ce087429985668c23438430846d380a203ca368c5b70b5a16cc5dc46278a1a189a367c50d0a0e14445d846ab869a0d7a337c66f167a15245a0466f8aa2152c59c466d8b821274279465d8a0a24920e6c1cd0e310d860e68def06c237ca0e6c1cd1aa518ae49186278a2225822b2c30f1235158e280850d0a162cea240cb350a0a2cc2233c0e5256910de03180bf19ad10d60c6821303890d8e05f90d6836b06540da432d8b420c0c17ec4a900550bee2d490c30bfd0b460cc909e852f0f942298474852b14ec255839b0a6d093e41088350352208a100c031185d06fe2b180bb0ac906460278098815316ac247929d0b9501be26f92c28017200c3c1800b05f60644037833f037e02a41a38201049e00c423d848100ca018c5e285fb0dfa367476d8f151c3a0594671424f80ca378c61c420186a60d1c23d80b30162019c032820101420a5c0af816302ca3cdc78a8ed31e123be496a829505c60b441278eec852f028403280b30162019c76d8ed71dca3b8c96a816b02e23b547668ed9052a0b8c168824f849a34ba100c347006211ec032833f00ce01641008edb1dae3b8c36983d91c3201ec106911e84030d1c23d833f00ce019402c8201086a093c78a8ef11c3a0f643728ecf041a44f403e911c849f019403380590da60ebc70d8e251c3e0f6403f8728840300c467140a9837e11ec032806300162f1417d819100de0cfc5e18d7906c6080419780a9052e093c69a40a987b2019403180a9002e1b4c92e86e51ade0ecc6b282f31ae6032c1c786d10255093e0328063001606fc0c8847b1af20d8c1ec806f006e018c03280671ad60164106911922a2190c0418d6903ee10da100c33f0bf2367417e41bf80ca002c03182011aea06440df806f25f20cfc03280630046005c6b38325188e12bc6b4806300ca019c6b5818d041a093c031806500ce35ac0c6803d0cc619b40d5822b0311093e88592db038d080619f8191001606fc032806f0166019c0118017004200c41a683531e5a3bd41928c47095e3ba40c691870c5a18bc35a91510cde02140d58e2103ee47fc79283d305f2492c1c841bf80ca20041a3834d1e21050e31585fe802b0634966400b80de0644401800b028608040df801501020fb419f8023002e0c8c76583c2802b064403782fb1006002c1008143037e0f343a6806700c600546d68d3b00fe018c0338d8702c20324127833f00c6019c6c38de3016a02cc05884331b660cb41078da708ee11f476585fb0fea0b8c16b432d82c2032405980b100ce018c02c87430c32061c12682dd05be0b646d3401580de0644401800b0402050c0df833f0192018c02c832d1b224bdc00a807f05f2311c1998d85007a0634106865c865b0cfc1008023002e200c3c1832300de064417d800b028606fc1f68ecb07860f343a68de30192018c1968433041a119c03f807d1bd2360c23e86e50bf5119e0b080c900b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c51585b5145f152c11880b5054e04e45d190c1173e20545ba9067081a16442cd859f05420abc16582d1246a18041ca873718721c5c1f4849709fa2e72385d27f0e151a0e57d8683102f18242d180b50a8a4a6a341c683171a1a0c57d828115120a9c09c8bad0b6a43045178231102e2ddc833840d0b36167c15082af05960b4491a83951872117c67c90b11baa1cdc86b8ba495f72bec341c68314da0a045c88a23137e2dac53e81a90b6608c4853c491081a187c377868f0972108c1244c578b7608c462b4ef78126056a4e4c139054e0e647d58f4e8d0704e424885a3016a0a9c341860905024a6c7bd85450816166c2cf90c105423b4c15782cb05920b4401080bd072a30e422f83e91baa1c1c86990bf151a2dec51986f30e051a0e8618139054e3dec853859f05423b4c157821b214a1a0c16c8e59072a30e422f83e91d861c1c86990bf139e2ea438181a90dda314a383c54b1ded1a0e09c82a71ef6167c16882a1055e430c2cd859101723c5485c815708b602041c691630e0e1a0c49289cf1c362722861c139054e3dec2cf82a1055e28cc50e85b32185439e0d488c48de708c42dd86f2a1c3152c86950dd824e055286dd12524e1435e2478716a1a742fc86e8604a15b31448568e24a187152c6b0cd61217f124429550b99a1e13f285bc54b0a5541a60d481fb20d249c2853c139054e3dec2cf8ed300362ee478a8477015e02740ab4bb982722ee422d4f7b82720a9c8e3845d1e2a3dea84fc59f0b2217c483285dd8506177284ac1a925fe07ec834c6830ded419609c82a71f3e3c54832506782720a9c22e91c7072a3c5423b506588b641561db8156a07f08c481bc1a920434ba4938501f8212055280ec3e71c3e0eb269ec2311a793fc682a85cc9fcf08ac4864fd387ca0ea27e7c3df07513f361c683c09f970e3418583c09f8f013c0ac4fc5a51613227e1c54b1b393eae04981569f3f482c1504f8d863a133205ac0b514da182478989309e6f00a479b4ef78a922ea2536c8bb142b08ac48740b5816a285405a8a6d16b92b8e2a585b50bfd29b67c6813915c637e405a8b5b14da08c42d78ef716be117c2a593110e6e1ce485a8723048e107c2e642d985b2429a7cdc3e5074d2b8e05a89b3936608ac5714ef782723bdc22d4f8d816a2d327b7c49d09993d462a585769cef006c01483229aaf169424e922494bf48fc2e54a0b8a7e024c6ab48018b6a18023adc53f003a024c18f8dcc88ff11fc212457f846216bc12a43eb9462110c505432d8886297a0d0cc6f023502d6153832d02720fac78a853f08ee02d41ca83e90afe117418b8319063e16442cd841500560b440d084fd0a4515fe1f0839507810fae29f8e7718710cb63ad832d07d512f6031806502450fae18f83170a7e12f2196ca230eb60c64596831f062e0cb42d383eb01d21d6c1858b8f0b9a1c8436e84250afe49f21f5c53f0eb60c5c18f83eb097b06847b743eb854e2004237875b063e0c6418b815502b604c404691ff07760cb42e184e907d639647b7432d897a148c79b8f51003e105c1964f37804a105c79b4e598042079c05e432d8b4a3cdc196908900ce02cc2b484fc965b396459648018a7e3e343ad8319063e0c5c16888010b823dbc29181a09edf3dbc7a84f8d8c1a3c4a596cb2d087a2de23adc53f0eb637340498f8c9f2342ac2674a938b5216bc2d58a929f1b35ac05981e71ea11d6e014801d09421d6a7c3c4970a9214aa7bdc3e508ed3dbe05981ee9eb714444664f598a22282a78fc27f1e3d3d5e2a582fa9eab3d3c1504f51854e3d3c01581351da53d3e11f824100553d362d785ad1499274611589d09b9b37341e24afb95f6272a79bc5a50bce08fc25185a09e63017489a4f258a964c422adc4970ab614aa400c2c710013c7e16382e69e33154428285769e2b02dc0be90a69b0b14fc6c24f138b4a14fc74c4f0f81d20552784c1a91dba108c85b4ef98b3613f277bcbb90a7e39da196c5e7005608fc1964ef58352142c779c5a91dc53bc617f83aa9ddb142c2888b329dd716a42d78a969dd32bd4773c22b13853b8e8cd8ee1a0ce1c842be86909dbb06a4285924325fe3b6e2bd92e89db319fc3904ed7835222ea76ac9c51c662a0a761c59b0b223b0a769d09505413b3e118927c9d9716a47654ecd835222e2765c5ad16e53b0e0e784fc9d7f41942e44eb381d249d2270c49709c139e673c84b89c37156c70d90dd249135ae6b581ee900309fc4004eafa4824a4a74ace1b21ba3a52755c1a911613a6e2c981d309f935ae2518d6a9d33179c9584e958ab616c42ff4e9384621c5c8d74e91887e2dea741c43b071139fe2c1858709e50a0611c82c70b7e0a0416882768a130b3c91a44e18666142422084e10b991ba6374871e89c31c9c37c84e09cfb123c2d5918a8b7308c42dc861e9cf71344265831f238139e693b824a9cef0a9c09c84590b36167c38a84cf076a055a72cc43f08862c6a37ac491046216d471286950d1e1bd430f8419097139460d48ddb9bb6413a70cc5e71c31391e2e687210de242d425c84230495386615381391c3138f628792949c6b10fc53b4e338352389611882449c3f0c149564e1d887e2dd270dc4970ab614a25dccbb9054e04e40ab4e1988b216242fd4df9854608e416382a09bd708c46f54ded87be12225d3c55b174d) (ReplayFast.packedGroup 6 0xedc2f883f721262a0c153847901760f9416c83c30782487c0a582871a991c5e285871693a316a428589a5883a3aba40ac443087e26923f8c443087e2c62379c4f7136e10ec05a82a70bce1bcc3f885f10bde02cc83a88150b3e471a3f8c6f3016a0a9c2f389df07ee1fc44e8859f0b161bd41d885fa93a302d46ea8e188de7274424886f3144d02ce153813913ca3e7c2cf80b30de9279605a82a71e2a12124efc43b091602d24dbc0b50c0e0a9c2f38da109ee10ec9098a831742427c4f24815816a0a9c2f3813920ca055c83a83b318711c5e0d48ee28deb04e422e468383f230ea297c38d0a5d1516248852889ef13dc4e28717016a13dc3058683054e179c40a859f0b1617ec2a289e50de9205637086f48e2f179c05a84f70c160a9c40a858b0bf608e42cf86830a8a279438b89b6902b13dc37080b50c161a0c15389b70dc2271405a87178c160a9c40a8e510e2e28a24e2c0b50c160a9c58246e182722d64370493d881a24f24dbc717138d205654287178a16468c6b344f78d0613dc11c8717102a1bd24bac22b12e91c5e27b8239045e1a0c4db8717138a12444c2850b0b5e205c20c8eae938b142c81b47178922277c28585af209e3abc39084190e2d26de27b88158b160a9c2f388150a8a26dc2fd46f59c8e289227bc4f70d06271437a850b0456173c39089c714571c0450dc54b217d267e0d48ef28deb289478489c289ef0a9c05a868302720a841578a6d01020b442e2850b133e286c37a9291218a1c8438f85470dba414485d845f238e30e45dc840b0766055484980e90a4a109427b830f0cdd1bd637a89d29437142c15381391da6079c15082af0922359c11589b5137a28c420682cf15f9267e2858a1b13fe2c1c4cf89251db24a4250fc5c109e9286e2858d67140641a44d149c595f22bd42a5850b25222e9c390473b881a2bb237ac22b160d1a0e39d86830b160a9c2f386f50a8a17ec5aa89b7816a182c11c859f054e04e48e3845d08da11ac1d3815705b20074056809c8deb08e42c5822f0b3e02d415385e70dea182c2fd89b713ca2e5c5cd8a79138a2dc40d490a693cb0a9c5c649b78c1628dc50f89e5092210342dd861f0dde35241db8a0e8deb08e411786f5102a1bcc24889d0902b08e42cf80b5054e04e48e3845d08da02ce16c80b313911bd65008a37143e279451c84910a9610342d98e928de72dc42068a2a8d071a0c05a859316ba1bcc73c8ee88de702d42c98b5d016a08e41178e590922286c5ba86f5136e26144ce89c7081a1bca37ac1a9102a06a459486f514b9286e5ba84911436277c504840d0b76438c6a446f38de6152c39c8d9c9d2749ac6ce4e79816a396615385e71b42167c5c6c13920aa1172386c6f10e1929b61538156902b0c3c25c46e1816a182c1538ed30dc2055c00d9201102a0bba39dc73b0d062d545b282a702720a841578bb908be43845b4473b94da1cea541c2a702623c5239dc73b16b22e5c39d8b5917362d6405a860b054e27145b885b3144e06a4853823115062c1616382ea8e771cec4e8c9d116091cee39d8af795ee08ac4e2473b971a02d4153813905420abc10d8a3108da0b3c61c838d22c61bec39d920d14f316cc2da8a789c330a9c09c8e1905424294235846d24692e364ea822b161129b605a8a6d16b22e340988ba094db02d415385e71b4237547748e59016a0a9c2f38da11baa02d45ba854b1cf20c3c2868a6c9cf32b5c11589a69cb302d415385e71b4237544e3822b15f12e262de8b889bab0a9c09c90650542315e16682cf14612e863039213089211e41f9848a971b02d430382a70bce36840ab83bd0892122a5c4c607088a14642ec4b758c0e11149404b5d8c0e11249024b59854e04e415082c9059628c615380b502723b4c8528021017a0e542358c38945f0c3c58a4a2b9506315c76a4815822e122a341c2a7016a179c2a28da0876f0fdc310428187f60fcc05e40b594621a0c05a881516b22e2409c82810b3e272422e42818d0602d45c4813916b22e8c1408ba1054e3b4c85283b702720a9c15082af0b520b3c5ae8e58876f1a0c05a8b8914562d641408ba1174616a45cf8a87145e0eda518c683016a0a0470e8ba08d9b0c2c1c346838d9a1a0c5ba8b8c8d07234c5188dd50d05391e5408e51138537565ba86cc9b7b3b6c25a42fd894e0bf2366c95711a628c43668683972216a476b86828d9b28c446982a702720a8415786cd16ef10fc49f46cd8d9a16a45bb46cd939e2dec0d485ad0d9935b609c82a09757142c6ad8f24974f1c0485f4b9d8b5235b25bbc5cd0e421c7c380905122c642ec1c68b6b88be116a366cf0f06c10ede14082a70bce04e47bd8f9f0b123c5422d8bb902ae0edc36644b9a5d212e25aec5cd072a1c7c61c905123b12bf64bc8817131128c614080b517420a045d78bab139a28c457e81a904722d7257ecafd050228c45d78b8f050227340d48bab027237e45aeca8b046216d48538b7895fb0a045c7828115fa2eac2488a31139a2ebc153813916d60a847698a8b055e0b3c5ae90a51cb20e5422e8c3908be0fa48698ec3174d2dd62cf8f7a96d706a471982310b6a42b4347861f08be102c8e34afb8d6a18e2536cdbd217d205e2d78e928d07391c20e841f1cf10a0653686830502205a341c683016a2e22140c0b50d0629b41408a87173e)) (q (ReplayFast.packedGroup 6 0xeec8a052df8bde05f424352db8a16250296ac5c104f9436e86d920ca5a736441d34497892e15242828a5e889f0c1422783aca587036401552b5835215e20cdc5a109fa066c10f826903a54ace2a084caa5630e7461c4ef382ee3bca6b8c05b00ba01846b8468785be083c34351e58bf2055a834d1e5230d010e0219068a55f391c17f80a6a55b38f42218ebe85170aec11b828aa1db0fa487652a98a7e1342950c501253b15442d88408a53317dc0aa4aab8b222aaa94ac19304de48ca623c3db188d4a3621690c0a507058c3265281a5c24a2266ac56919aa15aa93fc17b074e009c082468b8d1625842808966a4f7258446d81a911851a2e285850512b906160c286690d1549de06880f882570344095526d8556055a935d26103d944b60b0912ca4bb066427581d4837313140dc51e5a3ca08b292dc5c50a49495e1ef8402a1e7083c8794b93828e2e4a92ac2f907a60cda929c02f00d9493e05580b908050a3611b828ca49705dc0a04cb182c232c407b5249a0ae122a921c047036e06c491fc541099148f6156853d1b4148b6303848aa44b127428a84caa4270664908c21903a5482e8ad83371dc30034009855c8e6b0d241f8461586ea1cd212cc05d00be0962207d12b0c2a103c72c4dbd873a11722bccee10af236f2770cee10b9506e602a81b8a40b073c0d851fb8be2132a183c59b08b211741838f9aa3f349ac30151e98aa2141493951e78a961c34938470f8aee1c3c25951d3879e05c48e951e38746115a8efc171058242fa892cd59224a314a8ecc27f05cd42fe1e790d48df71bec85f4ee98a963ba41754d7b9af614a28eac0551d25470630384450bb146ee10686108c4716d431190b0a36b07a40ee80b4a33f016c8cf51af87b24b1a8d1c3cd085a4b1a2a7c0c300c605f42a7518f843202f28c5c3d305f20cd28b8c0cb02be04aa8b5c1650305457e06e861298ef05bc63b51118386444436f4b5d86fa030c23d8b5c9a1f14cc68747438dbe00c43a1514784fe09ea89fc1390b3e0a8221cc139054e460a208c0c9082210e289ec2a705411cc61ed818d0e6144ee29983a6a26b08cc146512d8302457c0365023868e408a88ed1b305154456119861ea203087493092ca8c8700dc32150cd812e4332877c60b091135762a18d5c886f05f421b50e98a764a32871c60724253d962a08f649ca3179c72850e18b7e181c1419282a1af017c986461980ba1862869c1632201430e02e93208e63137c398806ea183058472c435986b242ee01a806c8cf319e431990b9985e00140e34713a3f20d3484587130022000c91e50a780fa494a852c5470aed1cce39992909bb3022c1044d5b972a37646ad8df2a13f040413d50898b22164c0735069817e0272833c4d1099612841915065a20a18ba82ac03702c6337281fc4f10b413fc6155815a9517170427c432d865a2a2a7bdc3ab014d3d9625181ad0995269601581351ea91b4636889a49b0f0ad46c3919095ab117c24346eb887e110c56a452b8dd614aa78ac5f302b536a66d481ec9de705f4150497b856e0ad44bd49b7826e26da775c5fb2376055a774c2af05a92e6624f84cb17323b8e02a84c89db705d40a44ed9804a451a76ac7f302ae056c72880d722e6014c0538e9385fe00aa556c443155939e61d584a105fe133a72cc0c901f1394601480250bca052487780b91c8f47dc0534e1984ee044413e4de1843e07526eac5b523bd365e1cc83c09ab70d146f04d49882a04dc6a48f9b08b9352622b8459074e04dc8444d3b82661162682c5a924da46f2616c5c116e61682518ca3111952ee615a8a3a974f00c40364ba191e2241415889188f972d643e588e0973703842d0436586960d946dd4b99893e47242654b7384762dca5cbc04f18592e360bd81229707040408e4b73847a00aa5aec3e108012d6615b82bb11e52cbe11081d4963f16a47f841438b52050a322c05f0c892c1e15a8603236a0a3a582c287200504be0978afd81de054a57bc45f0bb929e653c8bae95eb025c1e14aab8b3e09da542c2b51a860a3a541c2b5056e28fa53cc443165d29b62218aaa94bb3f6c16f8f6494730ad4145474d80c21d32302c2b5051646d43024a378d361ce2518d19111e5036606c80db0b4128962d48a7893ff464415a819c93cb0ad46ac49df8116055a4e8c0bd01164a92005c00b0ee9270e2d68944936f105422c49a58b562e0a379c0ef02a91b866cb90928bbb356c98842c985923412284c53d0bc6423a1fdc0170046018c19383828727005c0118063064e0e1a059c4f7087602cc05a860b090e2a0c24583f307f60a9c23c81390dc2055c2c58093077a34ea059c4f7087602cc28480b50726270c4db8b97163e0fdc1db90930be22a0c23c83e507820c2c76e8a24872713dc059843b0a120e4c21f89d116e50e4e27b80b30876142457b843b0725142611c80b5054e04e42ee90a51da60a841f980210a11177615381391da627940f38a30872702d430385bf0bb90b661e1913b0726421a059c6f309ee0b6405989c313a2271a4bac5a913491c5e28589de816710ec05942d98de613dc21d80b305b22e644ba8eeb0e2d25d64ba89fe85b30b64285844313a2284481f8a66944f152c4efc2b705a902ce05a82a70bce04e40ab80b3077a0ecc37a8c390b1241d216cc0b50b8a10ec1fb80b3016a) (ReplayFast.packedGroup 6 0x384c93290d700fa00246fe817302ea37ec70393a504a210d2342c68521d705ec6fd468582ee37f40be8e070206380c1288685086b43ac70381031c064dbc6998bf5086a380286bd36f1a66040c701805f02ba310c84593471bf6435c709817d02ee381c3428dfca1af4dbc6998dff0206380c9d2923102ea381c9d190d6a74b4dbc699815d01f24e8e2149358a6df382c9b78e0702ea37f403e817d1c2605e46fd81031c0605741ec84330c894dbe6ff815d05be061c9b78dfb02e637f403e817b1c26040c701821300be057433192650ca94e6e3848dfea6df040c701815d26354d5e93081f4a597384c932c3d91c15302e1288e068e9705740bc817502fa37ec918874b1c25040e909936b02050d3e9b48e068207040c9ab834e820737ec6058e170332040a605cd3302ba4e749cf8c0b0002000c108861898174e7c0ae8c0b185e00249324c0b80b605749cf8c0b223e37f410b81751c0d24fe9af8e16869f047c7088dfb242609346ff8e0b085a4cec32c86c5069e384c1ec936f090a24fa1a7ce0b2426099412f80b702ee066493492cb0206134c2528e17069e13ca1aac6590d8a0cea1a7c3db015641ec704824d1bfe0d3c707837f06aa4e6c703434f87b60bcc1a0939b066e381c360817502fa422c9188c771c25040e05b81d509d6382c081834e858b423407e41039c2a02dc0e981031bf64e8c2198e1302fa37fc9ab82c4a74702dc0e981031bf6385412681d509a6057407e865921161b1431993571a660d4c036800706710d3e05b81d509d6385470581d3049a134c0ae8e11069e040c6fd842d01fa196484586c50c660ce438c833b000e38241e6806d1c1e415c69953a188660cea9cfc24d24254e761ed8e0aa737057410b83db0cae10cc70981771bfa48c49b3c07d0c31195e8618d55001a0cf4269926885db448c9b342c58ae2385c6998e0702ba02dc9cc824d0cae0bb434682c50d520a240fb8c60a73334cc70382df041e200c700803320d207dc0cc8bf103de382c2698533224238329cbd1871c014e5612681d2a7274d5c699539182f204129c7c1932455153e13685a10606038420b42f587960bd41c84355843e030c6ff816120ae01e42a78e090036384c17981d50866134c1aa80fca71b0be419b535181864d425cdc26f020a037c5cd50e5a1ca01b29b8c43326e14e2e0b28dfea71305f4650c53319414e1e29381f48027004400980f921d6071a9c2c4d30ad54e0e0b1820f0ca91106220938502223812220c10f08814d4e87281caa2670f8c8994441a706383c2208e071c160f6c9a982231c2d4e1609282611c0e11047079383879a382a220cdff020601947089383015a030c09282df04fe0a0c48b890b0882243c82d8906a707040c0328e0b07920f6c5a08e16a70338141318e02a4530c0c914537f9c0a098c6fd537d8aea38529bdc26f1c054de605680af0ad54976105820d0422380c92e8e16a6eb08341e6806107d20f9c7098e0d00fe37fc0b2914f22964dd49bbc34926b14dd68c58433084e37ec9b9c10f1c214dc60828dfaa6a70f649a98e12a6df4b1c82b8e08a6db15cc70b536b84c63812227c3e5089d4da612f8e04a6cf2ff46fe536580be19342ae865b00260e429b1c15d02ca384c1f0913388f611da396c1cb0e5a442c0009132a6c32fd49afc5711c294d7626f83db2296459419b935b802601ba9acce1126af04647025355842a0d346235353879a153c70753518aea383a9a7c2a702b54d36702934b821a044469983511c214d266ff815f243e37f29a3c10d1c09428626f82f307b60cf20c2c6a905be058c0c2429385260ab485044e589d213929a2c2ad0116056a4d1ca9116020ac4566498b9316294c15d8aa493170adc15a8a4492f725ec4be898b0576268a4bdc97b13120ac44cc4aa3a09e2a42528ca5105762a8a9a1c2df17b54d061799220a67f2f7c9708be6a67b16942a9533b82c210b407e53398192186299bcd311a0e137c657533580aa0c9a999c04b01e54b8602785a525c14cc602980f2a5c30bfc97046318b4a006c318532f8b4610fc4ac532d92c210fc4a04c41885a109c6204c2399fe107c611532ba656135c26c8d08a65732cc26a8c9aa65310fc58e53278b460a1c6645325a252430c991c01106694c8622485d897730ad415b8a428283038c0a04af1856e2ee2560cac114f60ac45784eab91963aac4884ac581a218f431c863f225611a43348bfd158a04b298cc34d0682377298bc04900f14c4e2b4866ca61b413c854d0a920994a069408c50a0e3150c83853058b261674279435f89fe0d4c1af53038b4a150484753019c0212c470452838d8a4a0a339c71d0ce633a273dc53f1cf5090e01480270485359629f84c88def4a4c75786f70af6359297fc0270826492e22e924b08ad3afe75f9292a55b143c9565203878e0f0c185838d24054bf615281e1005604fc7aa52fb872a11ac22b4b39854a2ce297bcbf725ee347297cc3970a6d4bde1a68d068d231bc4348857d096d4bd6269851e81f7032407d418f831a063c12251558b5e45547124ca580aa32941924ed79dae254a979c57d04894bc61758286a5df16942d18524a5db169402392eb832a06da974cc372315495e1d980c124ad1b0e361818d041a0caa973c18d25cb08340e352e3a2a2070a35bd0fd0d6d4b861da8326a283))) (q (q (ReplayFast.packedGroup 6 0x40c6fd8275018e44a43a6807f068e3834704845308e5098601282611c06198410f939504c2380c330821f020637ec0b78e0b086601bc6fe80e501c609d4063802518022ffc63b86590d8a457403f800d1c1a0cf414e84d3234e076429a82710b4119867038e0b018e040c6fd866104c2380c0b7843304ea457410c84351c2e17f4405466184c2380c1268025242110d60378dfd004e009403f84351c19196e26f812c84c3040c6fd816f1c1610cc0378dfd04ea009c012812d09be385c130807f1c1a087421ac3e70a6607d409f83ac84c3040c6fd827502de382c21980c7225104b68ad8ee1067901be674806f1c2e382c09683d31a1e3832096c2611c0e10d405881031bf6059c03e805d04ea031c88c91050cc2093416d8289025909861308e03020637ec128865a99d301bc70b81031bf6059c03e8e0b00ba09d41e483e707d20f8c3268e0d1c26383c36282f9086643cc19a4ca199b2384a32dc43504c2380c3308e0b020637ec00f80b107920f3405e8e0f01864e6c6994435886a01be70583db04c2380c0818dfb02ce01f402e82752332437c32d806f1a66325e002911e84c3049c1308c97004a075c3304c979c16040c00f802501620f241ed83d91c2e384c11081d9017a08f4073841503e109860128261043e4da40e9426184c23854275939f1c16385c1ed8661820637ec03e81670adb031c13a861884c3049c70581031bf6007c05884ff0cc2088413083c9079a02f4707856d018637fc316912317fa09349cc42618206049c27f8661044213bc6fd816700fa382c02e8275018e009c00c801f004a02c46008bff1886422c1308c771c260fa423c8415185a074a330d089260a13cc2cd80e6869f05846ff41c580da00140e24261804a4e520ebc24d03ad040e08184351c160d3c70193471a660f6c70280dd1bfa098403e8275004a098c0eb84d32696185a32dc4df002a38042b993611c1d0d3e9ce826100be03746fe807d04ea453c705934d26b9098606e865b1bf9040e70581031c2e0d3c70180dd1bfa09d426f83db04c1040e081856b192e14cc70684d30cc2382a64bc1030ad119861a78e0301ba37f413a83d304c3098432dc15f1bfd09869a6920a8207040c703865b1c0a09849a4465b87920d3c701805f01ba37f403e8275188646648a7864d0cc2437c8a5865b192e385c65083df1c16383c26f935b07920cdc382834926e634ca650c0dd1bfa01f413a83c9069e380c02f8c430cc2193432d8c971c2e453c8a58e0d1c16137c17c934d066d325e1e480c7004a0fa41f38e0b1c26383467482f9192d040e1a78e0300be03746fe807d01be09d401282af02d2040c65083c907ce19347058e0d0cb60be487583909943040c06e8dfd02d20abc1a78e0300fa038406f8275004a02c488084d31c16338c65085270a66384c70683d926c932866508ce2a20315ac08150eb8a4e338a081ce17273a382c702834f1c06137c02f80dd1bfa01f413a8169229e454c8a5810d2696040c6994ce383ea4b240f7434fa6d60d3a64bc39105124e1a13ac20b004a338c13a81d28adb383c0618d3306a6477213ac56d1c2e382c13a8ce3018e02c46008bff049a08f487584d30abe40fc07084151bf611e47098c970a663832875cce3041600940ea456d99c6082c01281d3042e381c9b48ce2869f00940e9427599c6082c01281d319c609d470b8217069d03fe88080fe84eb338c10580c7004a15b41f183e907ce383c7058e131c1a43ac0ec824d21e609d46fd843318ee4406846918a84eb0094671820b21d607646008bff01ba038413a826f220143ce1a693771a65435e11e80dd04de435a875c56d1c160f9c70682f907d2384c1f18e0f19c6029406380270032007c6008bff09a613ac70a834b066e1af488290eb05123d3c674903f01ca37f2875c20b227115b6105802503ea082c00f8ce3004e00640128c0117fe3d3c2b681d5207f13bc81f456d804e0a2410580c70162038420a80e51bf60eb46fe8e0d0ada134c705867308f2384a86bd2c905a1338e1068e0298ab017402f937b1bf5302e92f9396927f0b7c879471388ce066a342d35901860f8403180b10d0a02f410e893e8d0b415c06183e11c16018c0588e0905e60d0c05e8e0524ba37fc0868dfb02c210b40bc83db086b087470b4179a1860cd2058c0b11c15040e0368007066d02c60818e03086a37ec0bc8e07042602c470786851a660d341e6861109be385c05c80b727091a1621a8dfb0d0a043c389474b868233d2389c0b11c1e10d46fd817b1c2638442428349084e2c6a342c0b11c1e0f3421a8dfb02e637f403e815d0206380c02f81791c0e084c8a7914b02f6384c05c80b7067e1a1470884270676338c269856b1c2d10d60588e0f079a040c701815d086a10cc709817d02ee381c6fe9231042609449b34685867e0e041bb8e1518aa382221ac0b11c1e37fc1e687131a664d646ff80b11c1e0d241e686850cb20d6e36d83f0816337fc1ad8e110162196421a8dfb1c161a160818e0326761d2c6054435a6de4d1c699435ba6de4e4a058c6c5016210d470a936f1a66040c701833f06fa0dcc7088e0b1c12136438c8427085a43ac70940b1a6de34cc0558079003a006432484351c2a415c9808e09017202c4203924f1cf6248c1ad86270892384221ac1031c0608340818e030d0a) (ReplayFast.packedGroup 6 0x7b40f9821d052919e628582d48c3b4d041ed861c8ce30a74233465f8de242d494b84b48cb7127428b8f8c8c8b0ab40aa461787da1212308c5f10bf20ba22b1c3f7078d12062a184028883178c8769116869f1404247870e8147019c05142ed8a82133a13ac257085242c2138c30b071a43320ebc0ef2431071e0be84768133026405680c1213a07ba0e2c0c1013105e62a18af4825b0ed4778410385560baa038c563090101be0278e92803f0a9c04989a480130e5c002c53b2205000e001824d000a484c7014003800a380c0388dfb02f234cc001806f003e0314108820f1c2e381c705812d03320d4c8ee800f05da18b2002c20d0007000c0bc806f018a01c40818dfa800701c46fd834f0012001470181c700e237ec0bc8d3300b6447c00180330c32380412681c4838f01bc00f807d1bfa0664007d24d268a486a002c0711bf6003c16e80050c6619a46ff8161030100160bc8d33185e071c0008004801f00240388dfb001e0d3c00241c780e209c2002c0711bf605e4699805b0caa453c88f86450c5a459400291dd038e0ccc705400f80e237ec0bc8d3300fa027c6fe87a3001d00260bc8d3300e237ec703816d00124c6c70141c5832601bc058c0ad03a500269098e070162002412680711bf605e46998dff05be46c2058c0711bf605b40bc8d3300b6195433180711bf605b44028dfe8147064c9144071803e02c408293811c1601bc0bc8071038a0312038c20d02f234cc705801f01620414220934d0c2101be705801f016201c4051806f08820412038c2751c0601c470781c502f234cc10681d70c220d4470893631bfd075e13a8e0300e2383c0e2820d02f234cc00f80b100de0414126872c838b137c26c812d1c2d01be0388e0f04ea380c10681791a6637ec0e284d30c2e385c09681d707b201bc709461782f234cc13a8e031bf601c4707820d188e0f6c32d833f06a210cc7088e13066311ec83e41c584ea380c10681791a66016c0e28e1709be0f6c3c58c970ab907160388e0f04ea380c10681791a6604b426c865f0dca3832038c2751c0608340bc8d3301624d540e2834d079a385c30884d3043a02f40328dfb06621cfc038433182da381c0b78ca080e3016c03842758432019c05886711c1e44bc7068e0b0ce2383c03380b104ea384c1f0918e84eb19c470781791a6609d41a9812d1c2e4e2c10882f907a601fc0bc8d3300b6007c058914f2296185c38e83310679185e10881791a66016c8a4862d09a6302a13ac3d300fe19c4707806702f234cc33c8e15025a385c10882750c2e467c269803324be380213ac1791a6605c470382750d7519e60bc8d33016202f41f18e1709aa08449c5865e8ce34df493384eb26d9198620186a1080d195e1a6806c8adb0634019806d035619c431a44718a9225b21e4c03321c90cc69bf937083af0d4c308417982f238549a881791c2a075c70b8063016215d470783e31681075e9af81799c1649749a38dfb03ae383c6ff9359001b0f340b08349085a05e4006932482f30d240bc41d7a4ba13fc0968e17268e37ec6ff86851c260f740b08e0b196a10cc00d80492186382485082f31c060cf426981d70cad05e60b0842d02f10a4e1e68341189d07167058e03038a3804149936c838b083403083c9015e007c05885731c2e0f9c1f48e0d1c2601fc17c90f32716482c8cc8655229e136486f862d2296385419a9371084e093470881c5210234ca149c20d07ce38341f48e1321e601fc1e493751a6600cc9c5919e8397127c267412d825a030c6998e1507c638141988e03041a11c42698e0b039638441bd85d70a4a0a4c30883471c121314700818d038e442c316918685274994709806f0ad9072e70a8e0b09a604b40618d3307c60cc4701820d1bfe0a4c8ee8679237618b433480a324ca442c0c38e1303960b7416f824d180e381a238c12d07c602b42b54331815a13ac2b5412d87c602c4238820d1c2a38146ff83e3066238441bd85d7080e148c23d84d31c26382c9328165025a10cc2b6c1111bf50cc670a8e050ada34cc6ff83e3016210ec14991dd0c6619a43308331017919861118e070ca7058c402456d82320dfc83d8e11021a38246fd8e0b068613b6216891c88e3380c110929e85270d44705427587ae066410f807f003e09d492f8bf104de31546fd865502ce37f4926829d24360a4c0fa853d041109d603f80b118022ffc27384ed1c16018432a8b9b04e30d3c6fd426186a648820ecc16524a1040e965806f879202c423b80f50e81007e058801f004e040c6fd8e0b00de37f40ec83c907b60f641e983cd1c2e384c7068e0f08a60e9414b8dff050208841118e031c0e1a143848d3283b3040c6fd834f03b2381c10d826104e209340ec8e0700de37f40818dfb00ba09d4012921b243a07dc16e90d483b3040c6fd81d91c060944138c271020637ec13a80c70c3209861308e1300de37f400f80b100fe38341f2845303e202f2138c2611c2601bc6fe80b1017609c403f8e0d086b114c23c4271820615b46fd41d9843209c40378dfd01ca038c0818dfb04ea031c0128c0117fe37fc0b085731c2e40fc21a81d9049a1862138c2611c2601bc6fe8e0b020637ec13a80c7003e00940588e0f07c237fc05e8161018634cc138842d1c2211ec23884531c1a01fc329427184c2384c0378dfd1c16)) (q (ReplayFast.packedGroup 6 0x130475d426583261d1c6f08b2f049a3a94763816d09aa0f6c1aa80fc81ff064c03180fb008e06dc94580e301ca130407f813f06ee415c99e82648e23064c07d905703a608842b8900084cb064c635811f0b4209940e9822121bd193e461822b122d03fe09f8377008e018c90980ff055e4cf40c981b7023e1304263831913464a2c13280e50b42178c2f28ef1014d03fe909824d027e0ddc82b833f17fa193c3888f07201e405480980c902c203fa388d1c51a9904fe0c9804700c6200a07dd05701f604fc3888f2c900703749264711a0ae04347ff44f1806e203c66e413f808e064c0db87110442200c0c98b2f09de134c2788e87067e405c07d813f079a011c99e8063062a131c18c91b9134607542a78e851e4e4e3435e91510386389c762c1fd00851c4607d80470326018c38881b7251604042b98f388e233a1c19f80fb027e1c442b990088e231d1c269819303a6082c38883cd00c204347728f271e1601fc941938c9d0f193c9098bfda47a49a2327c2ff008e018c0c98e93267a08841f3880323de2dcc81f831924510e961d283e723ed04fe790810d1fe503ee909901706ee415c19f80470326018c126864f1d8a4104818842d01f606dc32c831506321b148c5903d027e3a4a327d2690c9e0ddc19f84d31f060f345fe86590d8a0cec2168f9297fb48f4277824d202e0ddc023933d0326018c5fe81b71d0e03ec2168d271d763d2a743cc2b1d763a1a7c1c64f1f050e961f383a51346075275dc31525160394616464fa02e0ddc19f816124a2484c126926909a63aec32786de9d773b2475d83cd267610b41aa5251a0ae0cfc8188377208210b480b8ec5251a1964362918b207a011c03181931d260bfc0db8319027d405e93b80c724a249740b09017049a193c07b5297863206da93bc0630326011c926526783ee1ca2932c0db1aae06da92ec10702263c0280bd25106ee415c0c981d30e22041c105822102260b9c80b8f390ae63cb280bcff3202e49742169002a02f405c0069018a4bb0b7c485525182263d9a926d28b036d48f63369228a463011c0db40ff885a03fa914c0470aa5486e24f91719f8a3002220c441014d44ee3699331099d125e2d58496a0cb45c48328200a1af01b4929803100050756033802b03aa074c20a8d56a07f0f9c59792b9082a40fa1d5c3e7227504fe90992690b822dcc96791a70756435c09f9211882a039a893d12721090a6e2148e16828305d414d8140a2db0d348dd4863815602e420341bb8376218c43e5053a09e414c6ce4d8b9b1645b47c349a9888626a2058c0b100f1482e0318045258547c687388dca36f10fc51051b18ae2410a8d7c2d31e9e3e7a8d4c46b08b546661ed90f6a11b423470b518f8be2122a60fcc1f1ab145ce1e18191078145761ce8004a2b71d1418c852295eb2bd417051498b5e3f428a3caf11565450628b931ea2730c640e55133850e047a88fc2e12352466a882c2a5055246da881c44313d544060d1931e9f8b1584881486f9eca3f120ddc1bb10c721bc4318886a1e7426499848638576218a146c2b1051943ae285857890df0ad4158886ea1bf15d42b88f8e9347167411e8fc49317262c4d150d58b26162c2cc859f26ad430e06f9390a15f0aec8584a7b8b5e16a453d50a182be060a704cadd1c11425e0be9132a1030f649d04d4986964c621ccc39925fd00960128d48a0fb0aac6ec4e998bce3a62059c4af016513de25784f69f1b182c243474b879a1d2a770c5e32479343e1f38d0e9db7109c8d746d18b8a1b42685c5391a153b560609140934b0a9c4d24d498032352274cc5ed1da91b462d486d09baf182c953445588aa375a70bc16724ed36a614e80ab015a3b6c6d480d7268938560ba92349c27114c8434e11843a14cc8bb4e0f8a7e0fdc18c83c09c1b0dfc1bc930a9c1737045fa8ffa9c1302d4703c5431d313816257851e9b070aec6c14e038442200a700c6c5052537fe24e92d723e213ca6fec449245937ee87081049a770e34699c3f7078133a607490dc99ab15443854ca18a86465a64bc48b20ae047263bc321064a013c1e14c558a7e0e6418b83c4989f0f8c2034c2f8cea454433d4c0b82ca058c399470d8a961c349494c018a6e08742b5470b8e1615da1a7c551069d2ffe029832497e302bc056856b0ad2178c81f4b9b854e04e47694af5a15e095256ec53b1d31072e29c81ca8c3b06a437890b525e612d2228c0610c39096e12d85ef08a233e457a822302fa2b74155817d044607c409c910905b5096e111817d15ba0fa412d8b9a968314342858b4284b7114467c822302fa2b7457a82ab02b645cc1f482c708ce071c3058cd90b82425c2d0825b05dd11460be83e908ee3364111817d15ba2bd45a0806700ca0fa427484510b1611e409c914705b5114657a860b05560bbc111817d15ba2bd4155815b168245cc1f4847902fa088c228813909ca096c16d4b9b88f204e416d4b4199b2019c0be822307d211e409c82db0b82335257ac22302fa2b741f482d7027211e256ec15724da4c1a04cc53f039643a40ca804d03fa02624b6c319255115962b289328f47182c94d474d85620aec56e474187aa0e3a396c1570096055238ec051009a0562387c04b01350bee27e84f90a8e13fc17d46cf95062932038c6cf00e11aee2368d3a8d4314ec98746858052) (q (ReplayFast.packedGroup 6 0x3e2c55f8f3b08ee066c8708bfd08cd05b621d85c109a6093405780ab02da11dc870907917fa0f44216933b0cb21b1421483db262a3552214d0250686200a1e8c4d31e5e3884788807b068619040b1815f1e0e1c4c768416d887612140b6842707b22c6c3ff83431aaa3c420b6cf2b208a39bc21683db00f63552068c04701f601e4061816d20663df467e80ad24be064c05881d301fa2dec78d843b09ce093405780ab07a20f741eb902f20562874807847905be114c65880d11e8d0f4602380fb00f202b492f81930162074c07e8b7b018605b478d8f7d02c231bc731807b00ba0284639416d81f631bc0b685731ccd05b602380fb00f202b492f81930162074c07e8b7b02da15cc791416d82da15cc7c2416d808e03ec0c980b1049a44442b98ebd02263fd207ec0fd02da044c08a8fee82db03f407d8c6f02da399408c8e4a82db13c407e84290142011c07d8079015a497c03181930162074c27385c1049a4cf403d85531d163e1406483d10c3205b40b78f6b0d6e3e022a9c4f101fa10a402e804701f6064c0588079015a497c0e9938f014209340b091111d7a3aa41e8803b24ce021a278c0fd0852011c07d8079032602c412680c318de398c8168f7d022a3ad4933911281fb10a402380fb18de064c0588079015a497c0e9938f049a030c278855301fa04647c48e6d1d8206c40fb911281fb011c07d8079015a497c0c980b103a631bc061938f09e2393402380fb00f202b492f8063032602c40e9933d018609342e084e701424e3c21484f10aa601ec07e8e8d1f1e03241ed861902de2afc35b8f8a81fb01ec07d8193008e02c41268079018631bc36f83db24ce03f236fc1610c320324750455380d2044c08a8e0a89e310a402380fb00f202b492f81930162134c63784f10aa60a4c360908b0dbe044c08a8e4e8dbf093400186df0ae638fa2a9c4f101f631bc72d81191c9113c60c980fb008e02c403c80ad24be134c0508429079a018c0e984e70b82093499e807b08ca13c408a81190aa63a24064861902da05bc7b48f750d6f09a41d281f08aa70f340b0861901923a72278c3cd049a3dcc0b0861901923ab40898fe488cb0a4c35b86bd095e454423281f7210910a602380fb00f202b492f81930162074c214855309a6030c63781b7095e13142788f2f1c523c5c35bc03b06820bcc14986b7062113c602380fb00f202b492f81930162074c27881190aa6030c2b98efe89e3154c02380fb00f2030c278455380d2043408790050ae6382a214d26708523c7408c8efc885303ec6379295020e04340878a5d1d6e399480890551efd028602380fb032602c41268c6f01421ca40fb84290aa6353494a810f041e40422a9c2111cce40e47c29113022a3af2214c0fb0142011c03c80ad24be018c0c980b103a6139c39481ff09fe170406180af01564cf40d1843b184a154c28a8bfd234e203c5978b73074611e42428211085240ea612c04701f601e4056925f032602c40e9926f184935361088f22984b10ec07d80a1008e01e4056925f00c6064c05881d309ce1ca40ff91b90b82030c05780ab267a2ff44078a1d165e09b479182171e092cbe21d83a5165d28760c9804701f602c403c80ad24be170499e9295238a09a450e811e97fb10ec11c83a5014b2cb40f8848481431ca4050804701f601e4056925f032602c40e984d3049a030c63781f717fa084405280fd184a3e5408a81b71d1e13140648f791a9a03da612c0fb18de011c03c80c3032602c412681f701fa02b492f84d3184a044c08a9004984b09340db84c5184a444c36f8e5f1a9b380432c4c2580063ac4893829281fb410c7c78e71022a444c76340a5814a0284126842d01fa1964362833b258e0d24915902497fb08448dc81f7014a083c6128bfd252a04347ef4bfd97fa011c07d8079015a497c0c980b103a6139c2e080c318de4cf47978e291e1a0d248e2819b023e482c180812f210a3c5a612c10f02323c0a5fecf35252a406a5bdc43b008e03ec03c80ad24be139c0c980b10b82030c05780ab267a018c13681b7074a1454597c479090a2cb2162c16f08660b148404abf82c205b47b64abd80f601fc7174a7b80fa3cc250ec5a1060a482a407c537234d15ee2bd85b315de18163028abe900740cc38c902481f703ec9344429885228745bc8abd239a2dea388c5ad14f519ce11588208c830bcc2b1413f8aa211c207dc13f01f5158e03083db229904fe09f926889e33ca42b98f34827f011c09f43a58bca16841aac415082600aa132c573200903ee07d819303ab011c0db849d248504fe0c9910c825f0d6c32040ff8a86158a07dd2690326011c07d81fd036103ee07d80470326018c82b837900ee03fc2e081d324520c549458b7303a2131c18c83a509de4cf48dc8ebb2416075409f80c703a2134c0c9812f19c632148e28cf905123fb47fb8ffd0ce63d0a097c5c1257e02f4097889881f70de42ba80fa827f099482b813f1d01074e0c9866d036d03fe0c9923103260de403181d3044203ec260928b09e615d4132837901fe044c38840ff86f203fc84442658326011c0319213036e0404945413f83260de407480ff20ae011c94b8ec503263b447108edf02be13c416f8f07238a3bfa07fc33f20ae03ec07f813f1d023ad41bb8ec1085a09946128047267a064c0319213036e) (ReplayFast.packedGroup 6 0x360c9068891112645744444a1f894a1a8458846fb8a961bea315c62b1d7128765a08b36941f172c8cd85af14cd15862af856101791d36507874d14911c9601987248e9b283c3a68a9a941f451c1588af114cd07ce93081f2935726ac46649d1829249b24e4c7511c4926ae0d488b28dcf2abc59a8ad914c21b9c50646cd8d9a2ac244ac17502a9222e44a80d1887e222a005c00b01a110a60058428934b002c5d843a580160e921aac00b06a9268e00591ae90df002c437480f8016268a401c00b1c290bf600582fc803f002c00f47ff801644ba037c00b00dd1fee00591d48fe7002c97e4795801630b23c8c00b23391e3600589a48f13002c74942c980160b22140c00b05011e160058b728f07002c4e4477d80163d3a3bcc00b1ea91dd60058e7a8ee3002c945476d801648d23b5c00b19f102f600580bc8ecf002c82d402b801600aa3b1d2710ea3068c225473f87362ffa398cca115ba02ca394d08308b51c4e92784888dcf0ac42d782331fa21a7c0748127045619144d546df955a2ac2366c50b155d1ade2858a648d570a9c89f86f48c3331dc84e4605853a36f22ffc43f164115ee1f484768ad3148c2654553945e2cd225ec00b06aa478c01543fb80161b9a1c9c43f140d0e2611588b2857f14ec94d42bd8a7a17ea141c13515f9051600591c703c20d52033c53f078d019612f921280c70a740a24059839e287a005c00b05060a1425e402385e61cc200bc23101d23f42005c0170f061814005402188be35e200bc7670f22002c0318023002e00841c48059070a15ec0db832708961d4202cc00b0f220cfc27f80590bfe0e4a02cc3fb00161e443b583890f0a13fc39f81f700ce019428f85c10c321db42a992d50b3a1e5403384fd0a8e0a0c16e8059233641642ee8727057a0afc3128563a17e15da2a9c5c10c321db403382af0f2a16a482c85530ac50e2600b802103621d8c1c4843b0ef215a478487848ad30c646c281cb0f12362c3c6438980c60e0c1c484ff256a15ec3c243fb8f22002c0318569070615ec3a885af0d561c8485a801700421e140db8e330ec6112c1fd46ab80c6172c2e684ff1d05190630582ab05dd18ae22f8f8c8c330a0c033806504720b1c13e45df854e3f222a7c3cd06690e4e3c485170ee90a0e25e806307260a0c005854f0bbe15a43c887850f12147c36680a88ad315a400545df8016177c27f854f097a0e4c14187910f1217fe2d585cb0e421b743c185ff00c6111c3be840d0ff6109418583830c0b0fdc3bc45ff887e1df22efc00b00c61e0c22383870af70c643bc4569888e1e0a2a7c00b072617042a7851725b1153e3c284bd07260a0c3c8854f0b82019c285879520b20b542a58563894a1e322a9c2330a163f442118eae8a9f0e4c3b8806700ca0abc96a82390eda0ad43ca43938726002a278c2312291112e156844a87271d4425e8771072613c42d185d50fe608ac3b190710ef1112e04b854304110e4e3a887f300c6112c1c484f10f060fdc1c98d9f0a9b0ab42a08da0889712f4225828689e30a1c25ec7830016111c25e44ef8d42166c8e84465891e1404259442983d60d521f7c0531f8d0f462d0829f24d50b161628def204640c219dc21b21a90b163558d491bc909262a683ef0aed07562ec858f0999074e2518193099505b676b88d281fb3bb46e38bb481f73324058c0b10a1618aa058c6271251029619283230a7e4c7a050c0fb008e01e406180af014202b492f84eb032602c42e08c6f036206dc0ea84c7014a438414185df0ad204549a292cf0786226a052c04703264cf407d80b100f202b492f80a1015e47bc27581d50b8202940d180fd02da39ac4668b15045e091434b872b237a2c5a0b6c063008e064c99e80fb016201e4056925f014213bc06180af23de06dc27581d50b82131c637831716e60e941e18533203903f607e8063008e064c99e80fb016201e4056925f014213bc05791ef09d607542e080d1036207dc052824d18de044c12e81191cd648640b68511107505b67998f931cea444c76440fd832603ec637804700f2030c056925f014206c427581d500c64cf405885c109de02bc8f780d101fa05b40fb824d1ec63bfc8898e4c82db05b47b3834b1ec105b602381b103ee0934637816d06963c048898e5282db3bf48898e4a81fb03ec0238079015a497c05084eb014a074c07e811502da3a8a07ec04701f601e4056925f014213ac05280fd2005074e023807901863a8408a8ffa82db0d2c74f40fd86963fba052c0fb008e01e405780a123de02b492f84ef09d6151c0c980b10b824cf40d18063087606dc0ea80d1014a0d541d28c2d1bc608bc12e826905fe0c5c2ef811f05ce03a422b845f08ba049c07e816d088610f43028b8682db1bac21e8aee81fb24ec07e8737262215ec2ff40fda16a46cc12482912206283a052c063008e064c99e80fb016201e421d80ad24be170405084ef018602bc8f784eb03aa03440d880ab01fa0c0c905811f0506029207ec43b04ba08e411e811f13a21b4a068c26d074a153a050c193008e03ec0588079015a497c26980c318de4cf403181d309ce02849c780fd16f603440b682c50ae638a42328f16858b0f341a4842d0676452c0cdc6d907e105b62e084d3049a02bc055816d1dbe3dc471c8f8f18d610b4179834300f60f6c1628563214e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c7ac49d99aca28124d3c1a30016376c471499b8016068c7ad8ddb10c925fe43784ff263e14fc2888a0510de13fc98f853f0a2222240058b0d16262c5c52c854b0b5208c458f927d057603a496e8aa890ff1f2c300486f8b8a02c22b1c2d313163f6a296cb01261a2b32268c3171ac909e60708278898309fc13b43ff809a01440ad41d38a7e13420d3d17f254614b2090c10101de158a06dc60b20d9002e09080db05ca002c0d384ff088e25fc437858f093e13040e9838701420ffc43f486f81b6069c4cd853f10dd266e06d82e5034e13fc264831910dd25fe06d82e5034e13fc4b6886f8a0a24d20e9c505087e250a090c0db05ca002c0d384ff0b3a08ec11e8771099a490c223838681b7269c0d381d3098e036c00584ff088e04841c341d381b6069c9428315134e01543c284ff093a002c0e98f6510de111c2e0827b00aa2e0c93285e30bd227da355c5e524f1036e0d3899b134e069c24e85c10b4a13fc26486ab01b647f484c92d704be097405380a281b713fc0d389a701b63d94355849d0992015418b87850056276427f81a71eca25fc90c8511105525fe9328113022e2f9206dc4ff01b51aae4d381a709fe127426480db1eca25fc02a81a7062e1e142e0802b02021aac050800b09fe046c02a85c124ca178c2f48dff05ae0fcc24449a7834e13fc2e0800b134e111c506492d887e24b2506d31f0be21d144fbcdff090d276628887da934f069c27f931f133714fc4bfc5111235229628889068017002c203465d8a8221ba1ffc2af07fe2c7c2a5850512c9101e282895487ff14144b442e58a221972005c1a7001613fc02cc5c125ad002e0d3800b00b20c7418a87851b0a12742e085a5039e0e945a64059834e0164090c4ff093a13342e0827a80b313fc02c8385001717142268b2d07fe069c27f849d256606bc2a084c91eca17042d28121062e4b5c0508be51cd6002c12e8122824317142268b2d034e13fc24e83ff0a82132495981af1eca17042d284f900560c8c3c280a1074a04845f2827f0f2a183483988a485c70b8c17243ff83a6069c29f8511161d0b5e24e85c109f2074498941d3834e13fc98f80db893a132402a85c103a606c202cc1a7093a17042d285c509fe266c02c85411eca132482b82d71b0a21bc407836f080a19b496b8bf101b62e0a16bc4ff093a4acc0d7854109923d944cd85a510c60ffc20383bb062e00ac05685c112fe183465082d71c8e03642268b8292ff0404056827f0c8e036408d405989fe069c4cd80591b0a25fc29c8405244619b24cdc3e30cd925fe02c849d0b8213fc98f84c9063a481496b405989fe0ffc29f931f093a359402a81b1173201649118c4e83a7074c27c4971a20e029a1c5c4ff09920e2c03a8790928303bc5c1427b81424b5a090c10104f602845f280d90241134627f84d1062e1dd244bd1bd0e4246cc15a8cbe912b047c09180451b59224e76688d0911f013c0ad487f954209da423c2cd059e02f23f7c47702ee11723edc43f12391d8e28789628eb305f405e41a78a16069a35bc7670915069e0d388348d5708f484f41a792c6069c4a9862b84fe19020d3c941122210fc31581a711fa0abc2ef89488c570ad40d34617839e2a2a2b1c1372421069e2b88b1e804302c401040fd88be185a010c6b7124624ac0d380fd004218ac05a84f70876158a010c92b0d6e248c0d380fd004218ae42c8ef5108d00863ac862b073a4ac401086aa8c572c3c31585628eb3282477a89a68c570a8c5868139230619022b1c5630c551ade35b892b141e1c9c49180fd03ca1bec44946b79256283c39086f1124603f40d386b70eb22c3c3b18b2a8eb3079407e46b78546182c77481e5124d158e1578872834f03f435b81a7112e158c285888e8ac721fc8cd871f0d3241442d782b71b3a3144218920d223e0f744b8816522aa15fc3ac8014834f276428589d912fe1adc2d780fd112a069c3ee87db13ee3bd44cd8a1105860b045068ef523361c9c312854b0ac62eaa0d3d19b0e3e41446288d9d07ba0adc34c85af086248344b891551baa15fc0d387ef02de4b324b8c9eb045625c244ac5af23361c84380889513ee3bd44cd8a11055e1aac1c681e522c62b6a508d19b0e3e41449068a0d83ca2b6a44ac71f20a21c8438090b502720a9c628845f238e30e42cf838d1ada3e7c8b188950e5a03a4214927511b127ae0f288d893b325fc35b80fd15b20adc5888b25163a10fc8298b9d0a96117c9588b3292ff1adc07e8b37143a283c39090b514224ad493a89af01d22c5c62d8b288d6f219453086b714ce27ac4bf899f13b127ae4ec85790346112c52c498d874614da448c2ad111b025c0ab48738c16040a07ec0fd156229945a182bb0b6a2c9c51786a7051503f607e888f1a9e03f4439888b112121ce07e888c8dcf182c17746cd8dce466a07ec6cd01fa238c2858873046e263421f85a9083e3f44503498da5221b9e390869fa3660a2a07ec6cd10e6298415d91e916622c9434f9329163e151c2a58a1f01f91a7e5308a0d057646b434f86e701d2049c155815490e72cdc5338a1d142216bc11b8fd1256a03a44d79219162d1b365578a3b13d62acc36685b50462267c7e8898d10e603a490c8aa8945f1cf43008d59241a151c59d8b3f22ba2c52448c873112e219415d90c50a8e4a4438f90510b52) (ReplayFast.packedGroup 6 0x5c033818f093209242a185cb1d5e1c841858701061e219469d916284931c441244499802e019c53485ad0b961c9c37d8a70831f005c47440eb8e22172a00bc01701d623640c784990456213224cc0670dc208c42d78fd101d2296c96e8ee6831f03ac48a4017802e03ac46c818f09311b862d7849ba152172a0c7c75d0b5e019c2e5872b0d661c7c34c90510e4242d411888a908620adc6ce8dd521360b842ac855702c2063c2ae4499802e03ac442401781d616bc03385cb0e4242d400b89c911b1005e07580170b5e019c2e58721216a299432291b3024e0a3455c813916a5005e07585af00ce126400b9218893303ac574439398de36921c5c1a322a909262e587210e020922132c30b01fd092624889df1d5d06ae07e857680eb117c370405780ea015a0d2c43f1379068621f8b7e81db110c1c940eb834203ac07685af00ce1cea0d0c5af00ce172c39090b524ea107c075c1a113b2068412480ed00ce03ac1c5822b10a103ae2d785cb0e4242d493a9155007a1c7c34c823104b212bc0fb80eb0836205c24c849b0ea606aa0d0c0ed0fca06841c5822b12f1068603380ed049206940d087e50b8a099429f85a5055a025c90c815701d203bc078921f0f220a1c3f3840d08fe0c2c9858a75099222545fa89f68fcf0e2c5104265888e36141fb82871ff606fc13247e5834203b4033838b045616bc2e58721216a272446245638b8a148a0d0c56311420694076806703420e2c24bc22b136906862e285af0b961c8485a927501d22a6c0d041a590661f9412480ed00ce1f9c24b80b50349125e2e281f7012e125c5168d85089a0a1c8018e4f089613149858bf5187637023f3c7e50b5e03b403385cb0e4242d44e4822b11751f96076838b16bd06ae82581aa8a5b31bc104424981da019c124852d0b5e1cee2e5871f20a23f0c8db452d8b5e172c39090b50b8a298493a8e1d01d2106454d88348833110c994424981da09244ec8067143a0e2c4534249849224b412485af01da019c2e5871f0a5a13dc1c5841913e914b62d785cb0e421c0450888a083430ab40d08644849316bc07680670b961c8485a927501d2287412489c90e760e2c296473ba5ba08ac4e041a182b6487c0d0424981da2d3c96e930d1569069698689f081db20a4033890f0b5e2aa437585c90e422a8455680ed12322d646b341a1850e0682076c5af0b921c9c3128721216a4b7439d89fb15ae26743f387e515da2be41189275048a03b407588170492359c7ab8463034a126416090fa955b46cc3229219024e2b8457592dd230a2a72550c5af15421722554c5af0b8a2a6c2e58aa181d21c8485a927511952a6e2239133243e05540a985f3076e121c245817b189600640824a758a7e4c749544a678576359a532ceb311b1005e00b88d894c316bc2e58721216a49d42108eae94b708ac4ca4a598a7e0c5c6cb4a4991d622b495a88c694770dec2924a2fa6161e240bc4a27931225ec6b34a1fa3a615da20cc23708312876827871f0b5e08c420c4a1189223afc4efc30b13f91dd615489de82eb13443ba406382ea018a012c0270049134625084d0881f01f455e433b85320cea135c26b218509d62d9827481a7034c2074a0f8c0e4c82506c3e9271105a60b48ac480d700cc0354a0982ca3482503c3e524fd085610a8c468e6b0f3439a49cd8a722e624d4c9a9139928160338a8f256a261a4fec52f219927de35f832e93b3215c1c5885e9337019c6e888d8925b28d44f1838b13f922864fc89db0716286244fc53f0995219e00e809500a6373220cc4911d5e106430f45ff888617fa42cc2b51acd158e0338867113e220451388a0880f15d48d840d19fe2035c93640678016141403388ed0016019c06884071b0a2392203c0670a16002c4754067880e10fc03392da880f019c28589531336019c28580d1088e002c2e292171ac6252449980e925ba25fc14385628717152c829406781a2019c1c58d8512610e2e203806781a2019c6c2892d1336034422384ff00ce361424e838b03463dbc98f92b310b203a46b188ce8717376c4674067933614140688935088e13fc1fb831912da14fc03380971db20e2a4d7c1391f3d26b622389a69337266c2828836933703444cd8d851059269e305848a9337142c41a497f8c160eda452c43f1701222e61b9254911304d4015486f856e231a3fec43f14e91f6e09e87db08b6167c77947db827a1172296c52d15210b9657582b11575034606882e480431714010435f9f4e1734074872102aa46cc6d5435786be1ff46e983571bbd0d961b28dbf06a63fb236fd11d0e6d171e2d4860081a321bc24e80d109fe3d6c28892b30346002c47187db1bb5034628886df087e281c36f843f0b8e0344288800b083e296c11882470d1e4144452822b135a26bc15b920c90b317e48c78b9702b51b7e7ad886f01a2144436f84ff134e16bc6ed8ecf0b9a068c0748721263e46cc2fc853f02aa2c345698139209a2aa236fc5c5001613fc44588591112219429f91011bb503464bf844310de127427f80d1134e1b7c7ad8deb13351b7e221843f08761a3c8ac86df0c16122c58585a50a7e35941dd8e9901b51b7e2e28a79016a0a2c36f49a78016238a4cdc43f08864c7c29f8b0a81a325fc22180d092ff25fc437849d0b4a13fc288899b134e27642638a090bca)) (q (ReplayFast.packedGroup 6 0x44ea180c5c11cee0c8c1808de3234e321427e41f38b820b448358ef903e518568ec82af16b6359c5af40d181a227422b6c27f0dcd11ce49885390bc6169406d882c84af261c7748988831f2394498882d0b4a095c21d856d0a8211cc0c7908f20fa3e344d3859507c20bb49598371080511ce2b685410b4a095c2d78a4f0b8a178c0f2908f0b96185438f905105a6127c0e587450a8207dc25782872426295c5ac887f0a8e14dc95c8473015e41ec39d4615949e15b441685e30a82169484781e303ca127c0e585af0b961c7c82882ad14ae2d6443f8eb90a8e117c29b89b7097a01bc82f456d84ae293c2b685af1426107c6fb456d84ae20b4527856d031e182c15585af0b961c8485a86c9083e49d22b6ca4f0b5e179441685a50a72036c2e58721216a0f5c93a841f04ad0f5e465836d845622aa12bc82d0b5e293c2d285c90e3e1a641b6854113e615b40c78e79211e41f43d18595014e0bb495982af06ae339453b907b14fe08c42bf86bf17ba2f345e482570c2a01fc1eb816109a600522b6c36d0a82169441682ad149e16bc2e485c50bc6079406d856d0ef127ce1b685410b4a20b41568a4f0b5e17242e28a51031e15b40f287798ef208c416985c5050e295c2968b591f3236dc68287251eb91de6465930d119110e611b829086db20b41b6818f0c16293c21c82ab16ae3ba45a94439949e16bc2e4836d105a063c155860b14e610e439086c9236642d493a80e902aa049c47b918512751b2646c8ee914310db629c882d0b4a178c06d877903960c2c52785af0b921c84509871f0d32414439386c9216a38945708b571b6a10c46ea90530e4a2d44115857306da450445947798a7220b42d28a4f0b5e172439081cb0ef246cc47b828b1275268e4fa89f3086227a23bcc5e301b60a9c09c886907de1de421486bb134529fe30580db1f1a269c92483e108060dc45684439816a0aac09c91e50e5a48043208439134d29de2a088d90556293c2d2860b14a23ba45144a738556169406d8a510b2a39e426780a71d32432c9314a698a2e3dba05cc39d0d42079460083e901721ca2432d0991cee0c8c1aa88648adb07dc3a281cb095e0cfc1ba8379050e484c7d08fbb0ada3702532c17701792986530884a94c70e743508c0126f20f8c8b94a618456220a23fc47f081a363c5a34a5b88fe10345a5498d811602442b0898c8e7736dc7d88f990e7615b252bc721236623c4482904d1231295645a822b1211294e4da822b15d5263e54e822b131d133629184cc94a3182c4504a4f89fe1d140334a4d8bc629324ecc53f13b1293629c849f13b129263c883a4948f129427e4a3f872e02f2513c31714e928862cd8536943b456c0e54a1196ee2562502c22b115d27de14083c293bf0fe45ff49d993b2133a487c31f099d154e487855286130c2401547099c7635147228e230e12395a32bc0330cad27767ca8fd71bea3cd4384901a93b30c0c5e0430986aa0c224ebc685005526361fd898d005527061f48c00893315dc1f68498925b24b45dc8a50937b0c5c015499b88be151c2774313812e0c4c07f486d937a266c43649bda01637241a8900c8dfb2e3437e499b86ba0d0c6e549859f8a491a4c1c98305760adc54e4983947a0ad4525497d86aa1162442cd89110a3d7a4bcc3130a760e6c69948698272104c1d1845c8e0f1c1c4348bac925b2b2c57f82b115191b3e56086cf05762a0c54f430987460c220f6c53b03da14da487c30f16c522a62f18c48914317942fd4885868e3d82436cdcf068e4042434c551174921961d1924a8ff716c466a47e7841214f49ab47c38bca17ac2f180a7255e1f0a3f2c52501622b423c1cd5b172a3ea43c144d7804224a210ec21d1b490d361a684d709b23fd21a6cfb509aa3f0210ecfb5069a3ee20f6c21d03d91f1691982ea8f870f1c1d44689841a08b4344915322ca42e21abc22322f50b161ab82c485d3441c1744783972a370a38acbe117aa0d045ec436586ca1c5239dc73b1b7e0d246dd473b86a239ca203c407209215cc82047159b8a3ffc1a68ff28df743b48c084848dd302ec8ab46e1845622d22a2c6e90b95138609c82a70dea1cb41aa44998de21c049498fcb0a890d8611c83990f090bf691382fd0f2909262d684e0844f112c9858179032a015417f87fb0f1a26dc6d84017802e089c436818f802e089c52a818f0456261a0c7c227031e0d8400b8a8109320ab404b82492432055c53180e90272110c4cd43618932089c00b8a9700ce23648cd8a050e420ab404b9219216a055c0749193150204e452341ab8a9606ac792424987ee368a113c017104a092400b806709320d843888227149a08ac4c1422780ce172c38f90510e421c048d98017087e1034113822b130a289c15380670b961c8436e8249002e1b841158a268dc314fc09c92dd1f5603a40778791084a0c2c26787150b3e1e0c22e42278f861f144eb897d14ae293c792920d0a96117c2318461044e069c87c4361812e4864156815701d203bc07887910e22172c39090b506c227745399193027228fa1b0c43f081a11fc18582ed03460d844634499802e2392124c249002e278c529806714ee16b42e587210e0229fc71a886b1522225c52282a725ba04e40748fd10afa08bc7cf852f0fb5092600b80671492126400b806704921b842d688688dc3) (ReplayFast.packedGroup 6 0x171429d906f05b61c9422f860510e51c968778dd707e60b2443942db8c160aac45484af03660bbc16d8f8d12fe04640888525188a31c45fb872519191aee42184af13ce214446c92ad0d7521464f385c90e4e1894075860b108614ec428906f08be0b6c43982af10a50b6e16d88728ecf26543b389988c0b0abc3028eb9138d214e75c860514510b6e0be821b05b52146075860b108614ec85182ab21de375c1f683f707e615dc2a388730a6e200c92b8156908b00a46ba4843860212bc07582ab10830ffc975483fa32633a489a480f8272471c39684288d571aac519473383d61e320edc5c503b629e2389c1770e251c5e46c899f13951bae0d983008d7725fc010465fa18a266c39944b7861612da075c50b0cbe005c07586bb0dd6197c00b81e5256a16bc2e5871f0d32414440788448dd7215c11581e5107d1aee32f80eb10a64ad400b81e5108103ae37580eb0cbe16bc2e5871f0d32414439091b30e2e413443e87570d751c5e44386cd10e103ae37587170e4203aa38bd1b30cbe06ec65f88608dd7197c00b882d13ce172c390871f2366414442988430dd641344f746eb873a41344fa87170dd6268a421ca030d9a27a2407c8510eaa1aee21886ba8b73123c2dc465f8a16197c41e4291824e0a423cad2b513a5197e8cd87770cbe20e23bbca2b0e411d9e24885a90a96297a375c5470009197e419882d0bc614ec32f908f0b0e182c15490630ef620c232fc82d0dd6129432f87670d9a1dda32fc53b0f46162432f877b8d4247442a38af68eef210c77a88548dd720b4375853b0f46161c531865f8cbe216a375c767095e1ddc95a86ea8eef217469f88548ecf210477a88528dd7210441f824f22a91b9e8ee820d1a5509d6828869904e91b861c691628da312943ca46bba2aa08c438b8dd518a2426c2ab816f00291aae95a89ce8cbf4ad4425447f8a7211fa30ac5e90bca11bc24585e307ee3f3c05383f522cd034e02e80d287a346341e84451868a114213dc37904f5059e0b38a7a8bff0f348b6447f8176486a239c23b101d018e6d4806287d708c411988de86030fac285804912a60fac033800b060211cc28585fe87d724ec498830103ee0b741f5847f0c290fae3058301055201241f5847f860211fc4164615a3361c7c82887270c4a16a449b877b0eee48345d5854b143d17fe024889c8ac745848f244cd9de611da23fc62b08e71424154864110e6079410d916105b6460c96f44678a4a33221f5cee916c10c0602483eb0601101e285896287d7142c49943078a1622f2180c049127624cc45a899f119d09b62e592b513cd099e4628963256a237212ec16d097648545168ba923361c84210865e83b717141f5899f1351063e396877c824b106440a85ff1dea03b202bc2ab1141012602b849d099a0bb42a09141031e169402481db0412013c1804049824a015c2668541228211cc52780490bfe03b43758d93048f10fc5364049949e063c02b84cd024a173c024825d045e1c8485a826704da049c509824701d21912136c5cf0e4246cc14888f884cf012444c425d8a82450424e82ed213217042d28a4c8093133423985c50092183444d8249855a1aaa024c12500ae13342a09141093a0bb473b9099031e09242cf80490d760ab44c68208809317042cf909910ca4cc492580490a6613f412e826d0235092602b85e3093a133417685412282063c2e085a51cd6013c10481db855a20b2092c057093a133417685412282063c2e085a50bce08e41528e6b009e0822080d2231df1039e3708ae080af20b423980e7055a171402b860d0c29039e23989b300af20b418382490ac6063c07380570202158c0c7882d049210ec527831d024a1e44012894106e6121422f8266824b20b418382ad0492063c0808a4f0a8210ec09286e708be25043b881db04ce11ac2368dd901790c1e2398563020210ec124882d031e293c36885cb0e4e1c7c3129051060e117c242848707da17c420384cf0b3612846f3845716ae2d442bb85fd1ab1101e242831d024a0dcc4a08790860f1b442e5871f20a2294c27d8f251149099e5ab8d8d16a10496242848706e247ea080c2490ac620b40c78307099a049402bd26905da128c2c7859d00ae1e44080898680af02440788056824b092418e882d099a158c0df818f088e0494959879112820dcc2034125831e20b41248307099a111c1858a4f0b4a0de41b8894117ca12143b8845f08fe03a4322811d024a119c1339260899b11cc52a447f88fe296a183c2490ac620b40c78a4f060e039e07384cd05da1e440788a56899b07843b840e7854e08e409a80ef020241740734307942e177c15782cf059a1d9c96e80e9088e12148c7845f1ad62e741858a5a849309242a085c51b6620b42e28249055a1504266852320cd09262398a4f0da2172c38f90510ac627cc1838a53131e225c4f2855115be2ba41248ad2899b03c44474307949e11cc2b185c513e620b40c78a17047204e45cd83071cee133252bc2a70c8a056c09a80910f21285e5ab85cf0e421c045a8855b16a527ce40a89d184561baa2b1c473105a072c0c7874514aa078c2b1837506f225043b84897956e285c44b8ae69313103488a4987a26e09f23bcc2ab22111cee0e7827c8c2b1aac5a64473831e20b43158473149e2ddc30a46e7899e0de426546c981b2))) (q (q (ReplayFast.packedGroup 6 0x9e1ff81b0803b00743e186bf0bc6179c0148c85003a1f0c8dc83570bc6179c0148027226e029a013cbed0b2a163400e802700521e245ec84fd0e2a2f542b8834315a241dc5f24357803a1f0c2f685e90bce00a41ab923315e61f143a643578bda17a42f185e7112e0d5c57982eb0e99225e2ca858d0bc62fb427e866e8f87179c6378079015e030c86487c2911f171451380488eb707940ee81e10eb60a0451745db8b7a176a12ac5b504aa28dc858487183460c02295c52b23252196005899e814b170424e84d11aca0c7c27c92050149217644f804890af1b3c488473b8b3e164439d4855835e1fca3a4c1af035a00aa35cc20d0e910c461a0863d0d72452c17982930622134c7024853831a30bc97241038c12040a428c27b25090bf62f382fc9087007c00b46f5811a0b8a05cc53b0172298a046c2a70bca14ec1ce86f525621f6c2c4859b20ea023223fc47f248d099e18c849f1b0a14fc600826718f91ff629f8d688f2b0b4c05347678c1646823a8c0670b95144e1a985128e7f0f2c8f94733a24643f421983d926461f82392c7cb17411c5e7b98f7f068e3652386c05b00c236ea379ce9f1aa20d1c74e456b87c615aa36fcfb507b23ef2368c00b05a9176e28a85da8d9f08ac45e46bb855e029a0ebc4d103ae197a355c2ad0a86025c775468580162e3a32fcf65005606bc0ba461988be102213cc2790b4118163fd88be87e707c41f945b98dbe18022bdc5e30a72036a2b0c39d2495069e94887210e0246cc7ab854b08be069a256c53f1dd512ae18b831f0f0912662a88bb684e31c341388d7a863723640d488c081270c6c04990e882671a141558093026643a21cdc39b219912162358ded235111d604b8179090a114c0ab41ed8a7647441ce83f8838b0e7484e90e903da006c0e243f3a1fe45ca1b2c43f0886247217ec23905f90c962f186d085b7078c14142bd82ee10d214ac5e30579095e2a58498839b4bec05e417f87f61a82099c32517fe3bda092d0b5236620fa010c0eb095e095c0bf812507ee12bc16d8020824b05fc00f8017004212bc0998979024904ce075801f002e05fc010843b091617cc29a81cd0a1610ec242845f0265073609a86048267007c21f86cf1d722512010c01f002e03ac01082ad089612bc29a81e3036d008600f813302fe1714257802107ee14942858b04804304cc0bf801f002e14ec2e284af052a0e6c4bc83c30042149463781cc852b03ac00f801702fe04cc24584850be614d423a85c5050e0d9409a829486cb0b4c52e890c826705fc00f85c5095e111c292850b026611ec14381b31ece401c7d181650306199c332915322a2461c33d8dc518de394a099c0eb003e005c0bf8447095e00842e285250a160a1c1b282a70d0a04cc1f94365895631bc1b242958e66301c14a44ab8a760f0c1e3873f02b50fce00f82d31ece3f744bd82df256a27ea046c53b078614dc04689a4826712ac1f9839d0a7611ec8e881330b3645c414044ab873a14ec30c44758a760e74235846d0786023405e91710b360fec09b8dbc87f3270429b417f8a1605fa1cbd1bf24a505fe075839702fe11d41fc85ca82ff03ac1cb80970b8a007c1438017095e05fc80184ab073a43a40bc836f089905fe04b81f70a4a05fc19f8e0d1c9e1c6c6e044ab81d60e5c53e8a230ea2376a1cbcb77072e1c9223ac5af0ff90fe639090b511a627243fe4397803e03ac00b82e30d5624b432f42e3854e1bd42cd857a8597045c90c4283936e12f2136c3f92179007e285801e826b04d437942678a760e5c1f183c0803f03ac421801f04bb12bc12bd2190896076e0ca913082ff0dd41bd930a803f095c00f817f03b61c848cd826d139d076e25786f102da49c20bfc8d90e2e1e5200fc4ab095e06cc421853b0bc6095c07585c502fe161c252801f05c6147c0b68fa282ff03ac155884304ae12ac2bd817f04ce076c12e8561011a0fe403b80c484bb12bc549924104b905fe15582cb026212b480f846f02fd099e07582ab108614d412b84ab0af612bc0d982dd0b8a11d42dc8561011a056c14182950a8e1aec17382af05aa099a35dc109022e044c06283f90a4a3ccc7c98fad208e39d40b7803903f2337214ac2950c0b07ac01545b984ae173c38f80eb0556210c255857b11ce2e2c511893d0b7115862b08850895b0b2c17344ab84ae210c07582ab095612b429a89d701de055409b87248a6b03c477b44ab8956210c34284af04ae03ac35d86a10a8e157c29a876708be17741334535873a14ec0468ff121d2277c1e144ab84ae2a4c2e587212366210c29d86bb073a1a8460083e907c6116c84e81270616181495a917f1321007e15584ad0956007c3c6905f095a12ac29d801f0a6a0f1237ac39d0de9214629d8537236a28fa23ac53b08ea45f497c457b873a1a8495887db0af51d9e29d839d0d4204cc2b08c008d771aec4f88b910d9a29f2099c39d0266116a392ca230d774ad44df4605815228b212bc0eb0c16210c2e284af04ae025c936860502ee1aec59c92a48d77025c93681770a86114c439821b13ed181690c860b21de3e341fb81150a4a1f9483881171991095e42184af04ae10ec4d383f705b7110c010425781d6182c15586bb0b9e1c8485a91b30c3a0b6c27b8767232220fc12b82bb21cd0b6e35d85cf0e421874075860b1086) (ReplayFast.packedGroup 6 0x12b47d98f531b4a09b47dc8fb5079a018417e85730aea3f047df8375097a3ec466c84d3228647fc7db44bd855e0b7c9c182e70fb912b605f8da504da3ee41d6cfb5079a0bf405780ad006a43dc03684d30c5a1ad42b98fc10ace149c17a85331f6d07667dc85751f7d02267de8fb503b239041d6826d1f720f3c25686d7240e45440448fb705f20e3a044c0ad0a6619ec7cb917703ee0222256c2fd04da0fc47dc43a785fa454c92941d99f6a3ef41d381d886bf15cc7e041d9817e36941368fb91f7a0bf41af81d91f650d7e1e7803518bd07660278fb71ea602fc1368fb9015a07641af81fd22ee06d426289cc86bf369432b8f9683b30594030862d0c660d7c0ec43a784da3ee41e782fd074e0d6c31b43a784da3ee41e782fd07e23d4c05f8da504da3ee417e86d9229612b405f8da504da3ee405782111f8214cc25e83a705e21c142698676897b02fc6d2826d1f720ed41ac8fb2895b016c36c86d522a62824000806c85fb09b47dc82fd1f7611561a48fb4875b3f0413685731f710bf619f826d1f7208747da80bf00c20f341a0834b1c823d4c7d98fbf00f60e6c8a882fd1f82084422742fd80c209b47dc83cd1ea602fc720807b073618e49c18fb10d6a0bf47de83ad1f6e0be41c8852721d90eb67a980bf1c8201ec9c18fb1192632541d6444fa23205841fdc10f1ddd0bf67a9816505f90eb6299833b089e139495e439b8386045474b42fd84da3ee41e68061017e39047a982fd1f2e00e433d81f90c7e021c1afc669065b08a40c342fd898a3292136c0c1018639046d2826d19510b2e0b281631f7a425c7d842b1900a3ec2138c73302163bba136c62f22a2030c6d280c11c8200bc04241d3985630a42fd417f8922025c90183ed04e1040e8558ed9082d024e1658a151262256c08180930016466c39091b3216a20cc1558947059607dc16d88d311f604ce8c980e921ba45fa049c947012620cc16581f705b6040c2e2826d0be204cc1ce82e3130a1c440bf8d8503a62cb42e48721236623a441982cb03ee0b6c47d828b12b505fe4a38093026645742a38103003e05fa099c103003e04cc158817f950e05fc5d142b18206019c0498833128e0b2c0fb82db0b8a361415882fd1486278419681a715190bf64198947059607dc16d81030b5e172c39091b311f60a2c17e42b18266040c03382b1175a49cc54441338206007c09989571066251c16581f705b6152c54688fb05fb040c2e280931b0a29e45198833055616bc1af413382662e8a136c103003e024c41989470bca0aac8d08a87174605fc2a3915d0267152c5cf4093820609b4099800b128e20cc16581f705b623ec4aa82fd0b5614ec1ce82e301260fec2e583f90e42116c8d9812722fe234a136c833128e0b2c0fb82db020609b447d895523d2256a136c8e91066251c16581f705b6040c2e2800b04da0bf64aa85ab0b961c843808f8712ad09b61ce847f143904ce081801f150e2e8c0bf8833128e0b2c0fb82db026505fe4198947059607dc16d8ac70576040c13685c68267151c38382e3012605fa081c8d30206256441989470bca16941558609154e24c2081c10312a5024e04981328207256449882cb0352251c0fb883305b623ec1198103055e32e2081c10310650ac641982cb03ee02d456441599b560562147c2ad23360ad439091b3111a049c147419d85620672174c00b1d710b2e16588ba85c704dc20a8dbc85b70b8c05a42cb906624c4225883300c60ab4420429f8a7a0ab4104809105b509b634f8736848737a404c81eb063e12f20ebc1a3149d05ae04c81e30a060c7c1aa41318b7a1762096c43d216502de2ca8d5d0a8202dc26884c9063204b41dd8c6f17c215d4568412d825a01e40568646825b17942ca858d0bc62b444b883af075a2f645f083e7069613cc3378bec816f178c2f380630a8207dc8d380b7035a13140fe9137190a0f1c31d8bf517b245145ea8b93177a2fb41ed803b182e021a05bc063028e2cf42f685990b2a16342cb85410bd60c642968b930412179c2f191a717a2017c2f2812d011e0eec0538bdd17c20f2c106857317da1dac5ec8be905f21d040b58d0080c7169415680972432223406b81d700c6381c83884ad1ca202dc0fa406380c617a490c82ad111a035c0eb80970b4a112c3a4831718aa433470f829f1b5e48ba031c44b24320ab444680d703ae025c3a4831718aa43340318daf0291018e90c82ad111a035c3a484d10ba2025c62a806302621d6c30641d783ae127c6ae81e30055075e18b839a80c70ab404b854100c60a146b9860905d1018e04b844b24320ab444680d70e9231540d781ad113e075c26290cd08aa4c2c5fa83df097e16942a080631b0a09b490c82ad111a035c34e880323b2170c2d0829f0485018e86682ad111a115490c80d726160f7c04b81f70a46134c687869d01b6198443182970c96018c17e82e7020a484c1658b2d1ae21c244ee807b0112084431c88a116460f74436871702c61952450d0351be24664813469d8bce36bc34e489f83ae127c6ae82ad2432223406b889f0396078c4de489f898a0e6c3a4419da43203a40ce91928af716942bd45eb8b4a133c2f585a091373614969489789d6088492f47c58a4a03ea3e1cafb01091d661f08758886f10dc12d474d8a7645ca1abc3f908ad06c60d9927b1919)) (q (ReplayFast.packedGroup 6 0x446472c820b1dde05cc3ff40df87be001c06f8da506fa100a06fc0df0c6619a41ef8007080a11ec0c181651f79037e0088e9700620f7c003806d067e100a06bc0111d2e0ecc06ac1c31c81020606487e080a7109c21983fb1f75012e0bd825b1ddd00ee1ac87eb0e7d00467da803b0096390400880f91ddd004606a80070076012c72090cf0a86024c06f8fbb00223ecc1a1842d123a0fdc7dc83c102823cf406b86132125012e06a80df1f7600447d983430126012c7dc83f700a60354049804b1f720fdc008808101be3eec7d98343020e03cc6d28fb7078a0f4c29d90f709a604aa079c0df1f7600447d983430076041c6d292530c5a43f476d8fbd22be08ea06ac03b1059012e06f8fbb00223ecc1a183cd00960fc46d286d9020e452c8d18eee80a713b4777401180223ee47da80df1f76415c6d2835101be00447dc90571b4a00ec76a8e411f6a014c7dd92530c5a448c07980d501ae3bbc79e842d1c2d00467da80df1f7600ec00383cd0692048c36c86d522a6042c7db81f11c82494c6d281071dde3d4c2168161002107c61da870e82473ed406f87351f75042e06f8fbb069200ec8a59153231616646d2925303e2390206fc1151f6a037c7dc821d079a0fc40cd86d881bf04147da80930076045423d8fbd02463ecc08584491dde10cc06f90f28247024c23d8fbd022a36947da8347006a01b4138862c820b111c049404b86b21fac8f9403b807639040a58f531e7a057c0828fb300963ee40c1866722a60d646d28123022a3eea091c03b1c8204147d9804b1f723d4c0a58f3d02be060c333915306b236948a58fb50b321d2a025c1051f6600ec7208f5302963cf40af804b1b4a00d40c18667013b454c943806c809704547dd81051f6600ec720814b02a2024c6498c951f6a0d0c02583b307ee0ef483a8fbd08b6109c58c404b820a3ecc08a8fbb007639047a9814b1e7a057c0a8804b0126001c04e8c93192a060c333914b1db63ef41019074820b00ec7208f5302963cf40af81050246415c6d241238306199c8a9812303fa2e5a082c03b1c823d4c0a58f3d02be060c3339153020a369410e91dc820b3ee47da83cd1ea604547dd834904d500ee0828da5007609b610e83a6807709b479e814d1ea604146d2803b1f66024c0038c93192a0a647dd836f08f60cbc7de83b902ca0c840c18fb5095e130c29c866708063efc03386cb07c60d342894299800e3ed41a892530c6619a40c1916b02c63ef47d883e1100509b67a981051b4a00bc66f90a0820b3d4c0828fb9022a3eec7da8349079a09ae2cb816106d610b40088662820b00ec7d98007022a0dcc0838104807700ec7dd826b1dde04541858da51ea60dac3339153250e494a135c03b02163eea11dcf3d06ba494c319866921423d4a01dc23b1dde3ed41a1803b1a2e041c6d2423b847610b47da423b84d61b0411d8fb484d719a412dc36b1ea508ee179834306720cd48c584d307b63edc3728fc081f30354999405d87c200d47da805d000e0584896918921ee18b41a684690caa425c1058fb1017a0acc0bb92391e79004687e9123066a004407c41f1800e1c3c1da8fb707960fc40cfcc330db1066e6198da4828342343a540df9b4a0eec72083af1f6e037c1a98fbf07a60be40a08c9d067905066d2802f06ce1af2095c66f037e3f02091d1871f2d041698b812281bf4ba492940af8aaa3f02056c56f1f81001e0038f52801f10cc7da4007800e3ef40b28183000e3ef41368fb9079e0bf41ad866a800f001c17e8f530112003c7d980ad1b4a473c85d40ad801e3ecc05f8e41015a001c7a98089101218e423480af04d60504777812b1e7902be05682fd00ee0412056c00f1f6609b47dc80ad075a3692056c00f1f66001c7a9808904da3ee405f8e41101218fc33485731f8210dc158400f800e3d4c04482fd04da3ee40078da5017e390403d80df1f760ddc7da8061079a02b408a8e9702a600dc05780830c7212f432a8fb10422096c7e040ad9ea6003c6d280bf1c82037c7dd8377000e0bf405580ad020a09ac0a08eef1e7a30f41cd41059ea63ec417391ea81bf001c7a9808904da3ee40c1866b0db61cd47da408982c605847d8826b1ddd003e03480071f6a066c0cf800f00fe01f47db8f3d01c601ba007c00700d23d4c7da819b00b6037c777816104da3ee41e6808922a6067c2cf80ab020a3ec495b8fc106760a6450680e3241e003a082cf531f6a09b47dc83cd01be3bbc0b0805b127d037e034805b1ea6001c17e826d1f7202ac13580df020a3ec411d81f11d2e00c40368fb50c5a0f340cd806f1f6e01fc9c141f1800e09ac7d88f5302163eec0b1826d19a23ee2057c0070b3a164c2cf80ad192607dc1e8408985fa4772003c26d1f720d7c0038da505fa47741368fb90a0639042568fb3009e12fc7a980891926325431986690aea3efc05786531f6102be05780ab03e2071c63490ed091613943058429189912b628184ad1c81140e28180079f6a09b47dc83cd017e390425f8fbb05fa1cd436c86d7229645440e18e970b2a001c19a8599885a165e0838eee8b2b02fc0428e40897f3ed425f8e410b2a09b47dc83cd05fa0fc436b91510735165625f8e410a07369417e83a7a4a600bc688419b9c8236941368fb9079a0bf41d3819a897f0bf405f8da523ba18b487e8089017e) (q (ReplayFast.packedGroup 6 0x233443288b30a860aa412b9063124e0a542c3877b123d081649484af125602c48cd87210e02247c415820511ea023450d8926840b241c147818684030a9c4448ed283e300cc87286b883b3002c8cd41c3a1c2024a0dccfc313d506a60f282d2833f0c54942419b832a27340dc91cb21d1062e1158918830f0e24483417f806e11c20b9c4d10cbd05b623286ef20a235641a784fb0862477a0afcbf702b3341c1a38cee828348dc86b413787da1862098c515026104be78f801e82573ba446c41298592211c00b41238866094a08fcee30995042e25084ce81f3265c4ea82b5134103de46388ad035223aa079d1f112c5037e1528209012a035e0f0802a81ab152c2a1817e801f055c39680c1001d033e2e28a1d0091033689c8048815f14fc2f285a500c60b6c06d80170472315c2ef409d91b2019c757409b855a025c0ac40898b5615142714053856a1b4201dc0530c9e00ec42b92b500bb08ac4654053807e215c01d864f0af222aa01fc64f02da3aac1158857007600fc39086f1116a014c18789ab07ee0c2c4558423083a224c12791ab213a13dc457405391564a4c18d8893049e02348f8804b9b2622ba01fc5cb0b5a22da01dc64f0a16215a01bc5510a962592003c0071ea5004614e9136800f001c01b8e410076004402d8392802301740258fb707aa059403f8c73007e3bbc04480071f723ed4008821d06920332008c04b1f6e0be48a9914b000e3ee40088e970a9e014c5d38da4811301740b28667065900fe0088e97019201740b28229030e199c7da912b0fc100ee7da833f000e01747dc816500963edc17c803b1f6600fc7dd84270a9e207c360403b80963edc17c805d000e3ee41ea803b07e2369436c80532296153a01fc33f00ba05941bb819b1481003e1de84812401001e04d800f1dde043c00380111d2e02247d9803f00963edc02e83d502ca01fc6d2805b013a453a007c00700223a5c0258fb700ba0f540b2807f0192003c894409b9f76004474b80890245001e003809b1b4a3ed4029c05300b9026e0448fb300ba3ed4105804b1f6e0f5487b84d30ad602ba003c09b000e3bba066c10f1f75001e003820f04223ec45618fc0813702247d980111d2e017486080cd1b4a03cc7208c6f00223a5c064804b1f6e0f5419f809b1f69033684586330022080474b408980ba004474b80891dde003c860908b0c66415c1008da48113415c0448f3d019e012c7db90571b4a016c02e83d502ca0332067c173000e082c05e83e304223f02044cda50022419474b405d80963edc02e83d31f6901760448fc100ba3ef40088007134a05ec08f408981123ec410b8fb500c2058c0258fb7019b01fc63940899f7a05f4003808907c21db2044cfb91f7a001c3b5835e80bb3ef402e8089019e00dc066821c819f3ef402e8007066103366378e4081133ef402e80111d2e001c06b80df1b4a00c4036862f22a202241f0847b08020eec06a408980223a5c7de80df1b4a00c4036862d08d2448c0258fb71f6a0f4c030807f01123bbc064816101ee195407c817702fa3cf47d882b9025102267de80d7006e3904027805d123a3ed40258fb707a60be40088e9701be3694018806d0c5a43f419b85b700c210ec03f8007192632540bd80f902be02240b18f3d1f62037490f876b04e63f0418184db0056062c30780cd019e160420840f980963edc1e982f921fa0cdc030807f000e195410580bd07d202ba06fc0d700ba001c98b40d780963edc7da83d305f23ecc06b862f01be0cdc030807f2176369422784d3041615549048fc081bf012c7db8fb505f20f4c35e80d7a40e012c1c78fb680bb017419f804b1f6e3ed417c83d300c201fc0088e97000e0ddc1ba8da51f7e00c4036862d21fa0cdc1a6876b27063ec202ec33f00963edc7da83d300c201fc0038fb301ae0f841be837b1b4a3efc87b9189069a18b41658655041602f40bd805d1ddd035e7d9804b1f6e3ee40ec838100763692037c7ef08dd012e0258e411ea6004474b803700de3ecc01f80f901be035c6d292871a2d012e7da8f5300960ecc7dc812f1e7a01f40af81370256042c003820b017a05f41078fb0826f0f340308c72825f042c15e812b80960ecc7dc806f1f660d041e68fbd07e21b640cf914b02563692085c04b07663ee40978f5280973d4c0858fb9009604be1f2812e80973ed409b80f90022324c0258da506c6010c156814108fa191414a84531fa505060258da500860d8c09b8011052e1912025c10b1f7201bc7d983590c6619a41e68061026e3d4c003804b017a082c0a084351e79050603e815f18e504de7a9810b1f7204be7de816503063ed40378fb30cce454c1ac8da522963ef4095c0530e95042e7a980df01f102b61a083cd01371f8421986590d8a33d2037c06f1c8200dc08580f880df0bfc1da804f064e01bc07c91ff06ea0dbc7dc8fbf07ce02b2037c0f923fe0dd400383b524c63d94037804f01364aec09b80110c8903e607c8fba824710847d940f98022107c74b40379f723ed41e680f91f7611540088e97006e04bc04240f981f209b46d240f980223a5c7a9810f01f1042e1d780df1ea503e67778161040903ce0088e9721824b8c32840d78766035c720863d0c7e454403d912b0cd2428479e80f302ee114c64840f39f6a01840088e97000e3ef436f816500a6) (ReplayFast.packedGroup 6 0x47c3a2876f03ca4722098c0010b5216b4405412d800214e43a8410783b21e5a053c7bd178a1f5203fd1b30f722f143e940118ee6029c008407ba36601f406e87af08721ec2008c72100f601fc000801f236600443e4881b103a041c0f287d4820f01f48c240dda3662f143ab401180f60044981809280ff0aa4000801f0e0201fc8eb881d01ba182c40c40dd802249e203dc72100f61c0403f91d70f2d01ee000801f0e4219fc03d810710361eac0fd81a3009220448d9800101ba02bc3ae4107a32a000400f87212366041c3d4879b025a01243cc8bc50f3a1d5405787a6825b1c8485a81a31c4a1e62083c7690002007c39091b30cfe01ec5e281fb0346041c096853b073a1e1c3b780cf0b4a0a8c05787db00121e8c23b8242825b19fc03d81fb034646cc5e28001003e42d4416804905561f243ea927502723c3a083c001101a1f4c02482a301771d9c04940a780021dcc00580a701764ad43b440bb8e421dcc05391b301763c7c39080a70e0245d4000800b23660374083809323662f143e980010a1216242c387d90ef61f3a083c72123661c04053917501ba000400587b9012614242c485870f7e1dec3db40dd91b22f143eb40118bc600440a340bb800204bc3ce8bc50f31029e39080bb0ed21c8405387211e3e46cc5e287d70a72178c8d98bc50eae169408340bba366027c3df8bc50fb20b1c3af85df1025029e8d987bd178a3c7c3ea409f800201fc6a581d8800300043a9404383ca1f3a000c79301260b2c0008ee1055a00446d082031dc20044303809f0c0e121c03d807f0086103c1568ee1002236840ff81f7014e39540c28e36814f168c338821b243a0a742df87e680870ab40ab8ee10022168c3039071008604e47e98fcf013e120a021cee10086114c871409f888a0af2021cdaf1b620522008c07f00f6179c2f28b3d002209cc6074011967a39442f285e7012e00440fa80a701760ea2000c001231a2cf2000c2cb1bfa0374096813107fa11143038487251e010c0a5800106fe044c83f4001867e000422985311fa50006000809f00fe01ec71b91e11a81010e22283fd251e17e40ad804324020064303848702ee37ec08e40dd826204b45c4878b088a181c6d082a7245a0fd42438151029a053c0bb80dd023a0dfc2ec84790b1e114c60091a70575037606e8dfa82a3181c2228487054e2e2416c81510086480400c811d02f637ea16cc78b00fa01ec2078c610dca38ac71884df1c5904c65ba812d825a1ecc1158798825b112417386070b4604b409882d90e621ea411587e885b301ec3fb87a10fda0c3c28690948263181c8d082d8825b11241738da10c0e43846fe90e308be0bf41818bc50d461a94371868100f62494098878b065204b411587e2865308ac3ee41318262215a181c07f00f61f343e8843d0f9e0ec41de8e6885cf181c03d82a721c2438c22f82fd06061f343e8843d05ce16f409885d90faa13fc18790948607438c22f860700f62f1435186a50dc61a04492822b0fc61fa43ee812d02621e2a17ec07d0f3e1e943ce879b0b762c1c3d642e7854e1f343e8807d00f61e2c1998e65029e3d2216dd1ed0f7d0b663ef822b0f410b2e03a879284e736c413942bd9dc2168c2a6907100fe1fb43fb83290ff1051e0a38b3c857701fc03d8cad1c850ae64f681e512e50ace257829f8b8a00ea141c2ad053e0ffc14142858bce1e52105c195041106ae35f90c700f1061e16482a080eb0a1403a410781b6024a04ec563041101d630481870125003603a82b90876024c159841d088610fc48e83f7013a14fc18c8e0f14b242f41ca83830c42424c2f9846d1c2602f40aa820b020e044c77d8fe31ebe00347f0409d813a10fc049843b00ce06845be919b0e4e1c7c31290510355027621d8093056601d421f8443123a0fdc20e82b900ce0aec5c286210b5217cc04e8edd08ea26e215dc41f083a25d437b91b680eb019c03a82bb087e2d244ba8b4480eb01d415dc43f169501d602481a300ce466c39090b500ea0aec46c40758126019c8cd871f20a21c9c31283650a9601d479242b98876024c159806705723b2c3f885cb0e4242d415e83f7231e424c16c8097059610fc5b642cb8632383c1f290871b323e4215ecb4f0092284c0d182bb883e092a15cc2b9087e2dba15cc067083a3b2c75742b3887e20ba158c8d900ce49c214cc2ad052905ae031816a852f002c2e541d78b5e1a4c3918e2503ae172a037c39d00de4742147c2bb100102be37a80ae84e7179434e427190a2450209ac2a7026909b6285857684d712a430b40098abe002212dc5a513b1094e2d28a488477088c37d422982260bba10ec2b71aed085e30381878bc21124870922d090e1bf41bf8cb5112a006469b4057850a1902007c0931256085c47a882b00ae43846fe90e30892238c22f82bb043a003c15582ad030d003e6fe90e307c211248708157001e31bc6d086fd22de2bca10ec8e3042e23d402b8127243e461444a86a7050a1cf46288906842f015c2d1882b1242181c48d82a70bce1cc48d08922840b178c2f2801d1ef5015e48d8093040a015c031882a80af24a4459805709fe019c4e680b080af024c10b88cd12524ad449185a50a7e182c4158057123d085e415821700c6061a10bc921040b248c257892b125202c426b919b0e421c9c31282050c16))))) (q (q (q (ReplayFast.packedGroup 6 0x29429f849d0e4e1894380800b098a028c0e2887b10fa3d442a583ed1f9a14a2051c05903a21c8485a919110ed017602c805d03a21c8485a849d013e068c12580e9048a08bc28b800b0b8215041388ad11aae127404f81ad036a36142d2865d074a0394322889880bb017428b89cc80bb0164006849d013e3b6428b81d10e4242d40d18245046a08bc125833f0b4a1704005824d0126111c6938423205209ec0518df30dce3f5202cc093093a17042e2805d055e016428b80ed02d2097c08d40ed8016017415780590a2e03b407e811f03ca05ac50940fd80ba0abc07e849d0b8205a682c88dc81fb016428b805d04be03f435f8585035503f602e825f00b2145c2e2849d0b8203f408dc00918c103f612f826f0a7e06d40318169023602846378079041202ac882405980ba12742e0885d00b203f429f80a500c602dc27c816904de097c050811a81fb017402c80ed055e002c07e811f91b2359c50c40fd893a16942e085e30a72342c08f92d704d239aa02cc05d055e12742e0800b1b0a016412f84f50a8e0b5450c405d81fa067c02e8972833f067c07e8a12833f12740da80fd0b4a17040f6816b8bca4c0c02481ad093a06d42a085a50b82074439091b300160e941aa822f0f0a067c07689ed02d6236450c885913f105ae1d1829108b903f66c280ed11a20764031849d036a16942e0885f06c20e942e081d10e3e414439386250016073c0b588d91ea23d5c70c80fc83db08e43f9802907490766455805d80ba21cc41141d18016466c4e18296836b06bc6ae804882f7464450288f282db08ac0fb81a3012614e42f185a52392472c028805502da20c4874882c82db036c9a7800b1232473447941698b4a1b22000c00102d9059e000933882a700046394151800211420a7c0012705053600092b6829300048bc40d38002034a0a3c001233d04c600090be802b000400a412d80021dfa091c0011a690456000864c820f000462140dd8002453a065c0010c35031e000855c80e70fa40e3405981ba127428b8073247e13242f885db018e002c02c80a10c9e184413791c30235016628b805880e7145c2e08073062a031c18e87850b82169424e851704d60e9400580ca81bb031c53483150b4a127432d87850a2e03740058d850b8209ac1d28b54818f145c24e8a8b022a031c95982d0818f145c08380c707c6045416b40c7893a145c54580a1022a3fcc1358107018e0e1208ac517022a1d12063c517098e031c7fc83e71135031e28b833f09a64954360908b08e6145c6658d570ee2093406380e101ca3c045fc8f44822b145c24e8a8b0142371419f89cd239607dc38d8e52820f145c33640d98b823c7c11c8277055e127482c80c583162312004c00f020e149408a804914ea0c7c273888f0bce08e42e092ef0b4213ac78f81cf00560e94072827901b20024637815314c100261678049063e14fc0e881cf047200241008ed30be6024c14083f30911002663e8009075e0ed40628846820f13ac97785c10472179c76c91c30142028c3798feb020e108c6dc4107820e108c7f0410784220a2412683db068e048c137829d1df6059c083412380021c341268fd921a6221208acf1f0c9d041e7a08f3f068e35fa06ec5db0be24892065cd8516a902164bf809281033f9c45c4073a382024a00dcff30036030c7ff807320060d2400740738002006c03980c31ffe0f340308f6718de394c08781151e023a8c0b08081200e021406e911319ae0b7416f824d0c723f7432a8c0704224022042ce5303ee07e48e48fa281030584091401b98de394c03c8649262e01147d18fe91d46006c8038ff3010218f4321401b9fe631bc98b80790032011400d8fe91992041c7ff808520062d7423d8f1502a63bdc70481770bf2052422983c4810b0d0c007401b9fe601e498b8fe9005a00646378e5305e6006c7a286131ff20f4c3e1838e803700046378e5300f2006c98b8fe9008a3a8c7b382f30c923e8c01680cb0842400c0878f0122220214126863902d249647ee9233000d02068a5912b1db6400c08780811e01041e98b8fe90682003a06ecc6f022a394c9228cdc81a307fc0da40a78a3e1ff4291409f8ffa012204cc3e114c901f6305926d0e26034203dc0971fe1010e2b8852a802303a404d40018002010c3908107025a004404f81e50ec900463cb80430e42000403d919b00fa004400085a90ae22a1203fc571233501ee0218721000200443e0919b0e6e15c46ce404380f6068c021407b8262027c03f81e5008601ec8d9815080f704c403d80a680ff01fc85a80010f72204c71281d90f8d010e021813080ff1c7c8288131013e051c021809900fe029e0d1809f03ca053404f81e5073a46cc85a86f10002091406e80a7004215f4866800b096d02668d98098808746cc04f814f008505463e78bc50f6d01fe0f2807e829f027c0f2814d089603720a6d1b3002201f416d87b0828f04c48d9809f0002026403181e500fe03740b587be8133027c021c7b7178a010a03dc063035a06bc04f849f0bc6079403f807b06aa02642558d5703d904c609687a10f321e9c8d9809f178a1e7437a8754825b08ac008409f8f1e000400882dd002e027c3cb401180021dcc0088131052e007c3c38001002204c42e585050f161da403384ff00fa04b43a281a31ade000403384a509fe) (ReplayFast.packedGroup 6 0xbcc31690fd22160cdc1ed8d2909d6329c0c692c0807300c42d285a3001e06d401c85251a4900e600785a5038a2f6c5f1820f00c20d0c5ef8321075e0eec5f38bbb07a600e40fc808702c7058c5e541c5801e16941ae835119ce0c841dd8683181106d65e78c8106a232220d8c3970cf5008e5ef8be3179e008c5e9415982be2fdc0188ce102b201040d88c708133338416f820f0b1617dc35480e503ee305410c8c610182026415041b182c6083c6838069028e0f6c1e98d310dca344a0afc5a50b46147a020c1b517be01045e741598b4a168c0ac83710a3905660188c8d19c2341c0a4cbf70066083c638816302920f4c68992e10d0e30520a4c14917ed00c60d8803082974cac99b412389fe1694082c5870b06168c0b5403182be041401840738bde088c0be86b700e5041627f8105070d047626c8966822f1694091410989a61a2a018c15f067e05642fb85ef0bea04240188387022e074c08e81111889047608e824d0e8631c208ecd07023a052c3a38cae82972e9c31687331a5a448c0648215212234c466c8ce0823b161c2c18e7f1c0613e2018c15f06f600c407a811d0b4a076a018c5a503b6168c2d281590a3e134c0d981f702be0cfc0188c21183200d40a5828705ba1a249098c1c8297093413181a9183900c62d185a502b2147c269815f06f60cfc08e80310b4a1fd40a5824d04c607140d48c98838b00c41268263084206a4653414b8bee17bc2d1828727220baa084c15f067e05642d285a317c62f7c5fb82f306f6147c5f784d302962f0c0848421177d052e2d287f5036617dc2fa842d083e0ce45df86c122621b4c845820b1c2e052c5e3415f801e4bbc0af415982b232ec0d8c0550b4a17dc2fa81b3108a443c19383bb041505662d285870b06168c0d9884517ae056466485250a3e0dec19f84d3197a33140d8800709fa46ec1e98cc114220fdc1d541b1912e466466641a9841a4d4c036415983ee168c8c4862f22a205640d4800b12721bfc41d8097180906a62d185a50162024c1fb89390b4a019c20381e50f9606a465b41598bee17bc177406980d206c40ac41b5806a00cc63f415f82be06c60d8830d17c506c61a2835317bd069e2d285a30161059e61f8d19194e336c67f8c2704a2084c1e68166833f168c508419b97ee064638d8c1482d713e434541158d8a04520b4c5a50b4606c2091c5a30d15047e2a4849882374bdc0074107856a20fa067c009019d040e21880a2820315ec04940fd8e06286a072c1f9045903864c9822b154903663fa8300815f16dc4c440a591ae464447f40a39b3a31441ee82b704621acc34b862905c2389484d8165002902262a88501091e09340e880891b1e39f436887270d721be431291650ba63c641e6812280bb14542de8a0e80b3181c049404d82c6083c3298669020d009e4878048801317040e88721216a169424e80590146179c11c85a1004e07dc00480490346092c074810325ba20b2004c49d009a017401381f7111e028c05280090b82179c2d282390b4202bc20b80e501b2097c89e883081b3028c01381f70b8202bc79b85e70b4a127411c85a100ba0134447841701c2036400592d5148e0abc2a382d512a1036611c82d103de0b3496a40af809a028c01381f7015e0404049404d80ba028c01381f7014a14fc2f385a5093a170411c85a121563b642628417023606541d2804d078a0b4470884fc804f047c02e805901b2029429f85c1014603f42d2849d0472074439087010016024c013884b0202068c262819b1b0215f44268195074a013429783c48203179c2d2849d0b8208e42d084150a7e133c18f8253039e079c0f5810103223b0c56790f113ed009e2e080a30bce169424e82390b420a9c0578f3720ba009c12d40d9823e016405181d10e4242d402481a3049603a442492dd136100262e2800901b1047e2e0849d036a028c2d2823903c20e9408f80631061047e02c80492396170424e81b50146169411c81ad074a068c0e88721216a2264152880702b503f6051805d001a03f40f2881481fb01740518f1f13a1028e02e83650146016424e85a50b82074439091b3216a002c07e853f023e46440d184cf063e024c0cf8169045624342558919074a069c0e7816b122905a60e8872100b2028c07e811f0a7e127485a91910346133c0498169033f42d48c980e923660aac3b38ff1076a1aec41f4169814603f403181690bca22e20b4c0fd0a7e127402c81d10e4242d408f91910346133c25591b30146018c18f85a50b82002c0b48d93133a0e940e781f302d745fc1ce812716d60bea0b4c0fd0146018c062411f81fa028c0318093115e03f429f80a30b4a23e42f280db045623ca08dc49d0b4a178c0cd8bc081fb01640e88721216a0124076c1a3232223da051c05903a21c8485a80a30092068c8c88874816f02dc98140a3907a209c076853f093a028c0d184cf0956016418f85a503a21c848d988310b820e940e78cbf055e1302076c0590016364c41440a3814612740da805903a21c8485a91910b4a21dc0e88721216a46442e08701048a15f411783a503c621ec85b887c814701640e88721216a4644122822f014621dc29f849d099e0c7c02e82470b4a17042f283a50b42073c0f9839d10fa0bec82c845f055e116c868873a814701640e88721216a464402e82450afa)) (q (ReplayFast.packedGroup 6 0x327c9708c98806700d42d180410066134c2d292e7221618b40368627009d01062698031001a2f3c63a804d190d00e601a84d30b4a168c292833f007200c427f84d30ae601045e78c75009b17fc64040418b4a168c93d80f305aa177410783cf02e200545e98033028d00e6018800d17d6328c64383c925cd00d6018800d0b4a168c28f868b17ee32bc106811b067e00d464681f120c2093431a93270d1a0b7411681f702d2021437540358b4a06cc8e581f7032100c69348031001a00e4018804f006a00340268040809f00342d285a3067e149497b404d8b4a06cc02684eb1a3a341c64683cd0066317a026c00f0b46169401d82dd0366134c2c3858309e60dd40268573191e34a4019927b1a1210fc91d404d9a3e33ec6438211006601b4316863521fa1a3492a80e51a1a4b8460840418b4a00d40d9803109a6003402684eb0082013c67d404da5ee0e1400740418082134c2d285870b06168c2798525067e15cc684805b19e500fe68e85731a6100d6018800d006a00e65fb8beb09d615cc5fd40358062003401a8cfb1a0e13ac2b98d08806b00c4269800d0bee17d401a84eb1a3a4bdc0078385007e082464692e1006601b401c8d12806b134c00685a50b0e160c2d184f30a4a0cfc026804f0ae633cc01a805ba1b20a4a027cd1f233233aa026c5f70bea00fc10492e1009a321c6868033111601b2026c573191e3454019806d007330dc8a1403189fe134c00680310aea33ec1a9800f070a00e401fc055267900e62d285f70b4617d46438033224234349708c11041207e4183927a806300342ba8bea804712c42d285a326590036034800d004600fc27f8386801b00c4043802300d2013c006803900de0cfc026803300da01cc319866901823194035916b19a61d64681404d8182016c037833f19020f4c62e91dd009a18cc63d86690eb245ac6454087809e0034018802300d2021c6408c03005e01ca043c33f006601b4317915100e619ec60440738b4a168c0849120809f0034034833f0062013c1d783bb010d013e0068031004601a401c806f067e169403980c125c2013c67b8c83064e00cc03682f10c5a18cc87e866904c234541f180bd02ba060c6334073801a00c4034833f105a01cc043cc8303623032039c5a50bee0bfc955815a801b008c01c806f0b4a17dc0068be705fe4b841d792ab02b620b2037c4ff0b0e160c11084f3022d0036037803f001a17bc03980c1172e101405e81f71796121c0c2817d17b501ce0348be300622f3c19f80230b4a168c5dd867b0c7a452c084925480df01a45f182f907a600fc0068031179e00e419f802307762eec33d863d0c72452c35a922124aa0e445fd84d30a4e08842b34069834e008a01fc0230b4a168c05880230b1200e401f80691a1e115c22385a30d0a484a034c02309fe01862d285870b06168c030403f804613fc2d285870b06168c01f806189e61a2a01fc47b007208841f08589230234bc037846e8073048c011c039067e00fc1bd8bf700620dbc0208c8d00da18b487e8d070046018484b8d31042a32bc10f87590182066c0fc8c1480c30dec683836f19de0bcc19f8d2d07b20cd42198c450222332201fc03f00720fd4049403f807200c42d285a3007e349464480870a3d00fe01f8039004600c4034809906e201040a4833f00da18b487e910b022a0cfc973806119320bcc76d833719560f6c0398cb2829300c401c8023007e01a404c837100820cfc0cc911b00da18b487e8cbd197643dc76d83db198e01cc6664115867e320463f82f31db60cdc64583db00e6323a04cc33f191a00cc036862d0c5e448c885915125ce32bc10f8c8d0132030433d8c1481331d6468d88031a5a311414d8c5880d300e4034838709a6008c0cf83f70c623784634814a80d3134c0af403f8b4616945fb92f5007d00365f18bef0b0e168c2fa858907be0f8c1f0853717e6115c006842716e100fe01c8bf717c60dc45ef8031179e2fbc01185a50b0e160c2d1803f17a6351c11186c3067e1c6492a8edb265e2f9c5f983fd02fa1ffa01fc02300ca2f5a01cc00f006216942d180390a4a323403485a506420eec3418c14807316942d1852517ed008e011803917ee0dec97740398046056426985870b0600e401f833f06de0dec27c8d0719de0bcc830862d0c6a43f4346833707b234b404c8c70807f00e49778ce1041e16942fb85ef0b460bac638803f05be07dc8344061a5ce326a01cc023006216942d18a3b1919008e0ac84d30062168c01c833f00462f3c6468c8118f6322402d8371041e010463f82f300c2322c036862d21fa495438c8337190610b41ed8c31191e13ac63a81a9142209341fb8533140d01860b883d9022a3b6a011c14900722fdc1b88bdf02b22f8c043833f09a600c41f685f70bde01845e9802325ce19f43628edb0e3210ac99783f705d62f2c204934315d501865f1837117be0bcc0308bdb067e134c2758bfb07b60cdc8a581630299052601c833f0b4a17dc2f785a300660524669806d0c6a1a341758c65160600fa0a4c039029e0dc40a48ce0829f00cc02d81590072021c19f84d3070e06d4667806d0c5a442c9738c9909d633cc1ed814f18c506d61798033067e134c1f685a300da18b487e8edb066e0ce41ed842b081210fc4b74087867e134c6928bef19fe0dc40198ced00da) (ReplayFast.packedGroup 6 0x14602c890d00ea014202cc8d100a2254402d806900b2024c15b82310892438c01f845f1c4a4a04311825506d643d4973406980a201a44a880931bfa438c1f6845f254101a602d89490126014412682dd106201a4040405b80b6239a034c00300c6181c6fe82990a9a3f3c14240658a0e003a02dc09321c2014602d894d12a201944a7805100b6005c0e887210e02156c004894a80cb016c4a68949129e016c4a88051002e01863bb81d080b701444a7805b00c2239c48685af11a2075c39c895108623674051857122d101864a480510102253c02d850b1d96172c39091b3121a239c82681e511f1016e02d894900c207944a781d10e4242d441880630092068c468919111f10186028808080b70144257803b00b6068c418844b125d016e46890eb129d01464a78051003e254402d88b910ca234202dc003129e01444a8883100b62534097850911f2253c028801f03a21c848d9800b12a220c446891ad01d2026c5a6405b803e074439086f1001649c406a887080a320c44a48101129e254403388310556024c3058ee91299013e15783ed08be089a026d19b0e3e414439386250b5248347a88ae305860b0409840458556236403380b50c163ba2020c2a71b3500fe347905115aa314201cc30f001d00d60018ca0806702dc4164031a4e21bb407e402d849a03ac41a40238d1e41442b88600801b32fc35385710e7a171a001c00d004600b421d85ef0226000c245819e800700c40168003001a16942fb85ef0b4617d41bf8e7f0d16107c0e94031801a00c482b85a50b464bbc058800f005a33bc1a18d068063000c007802d0b4a168c9778e7f00e2341c1a48d1c805b16942d180310a4a00c4016800d070204346624031800600c4019800d06fa000c01f800300c100c6016800d021e16942d18038805b16942d18031005a00d401cc0b11a4900d6977802d800600c4694800d006a0dfc01640358062000c019cd290ae23492018c031000600342d285a3006639fc01a868b000600fa01ac0c308f63982019c00d07024bba018c0310006003408c8113006a34a461f8d2318da032410883dd025a10cc6114031800600e4019800d0b4a168c018837d009a3492018c0310073003401980c306fe2fd400685a50bee17d4637807904120114020811900723222020c5f50bee08242d28c790073056c1274033801a16942d18041006600e400185a50b46341c026ce7f0d15010600180411cfe01346948c3f1a46349421984d512850136020800d009a0ddc08c8003199a30d46638cc9197608440b78150809b17bc2d184890899010600685a50b4600cc01cc3810a4900ce0018d29005b15cc68c4003801a008c001810d0232044c01c802d06fe0de46118033006a30fc68c8ced1a46032405640338046003408c8113021a00e461185ef090e00cc2d18c4116f100b6016800d004617d42fb8113023217bc0e9841f1a4900b627f800d005a169405081048073003401185f50bee00b42d281b3008e443c089820b021a02fc05080030b06162c3b5827d009d00b6011800d023200b420f8039006600b40748003004600342d285f70b4617d46448d2506fe0de468c8cff19da49ec10480bf021a31b461f8161019202b4691876b02ce13ac93440398066008c2d184ff008200e4909806504fe014448b4041883e00b6011802d006900e66538d250b0e160c2d18cff09f2047201ac00d023200e2016c003001a00d41bf802d033d00d621d8033004600342d285f70bde168c2fa81131836074c4b084b1184249240cf4003801a17dc2fa80350a5a000a01ad2ed0019000e0068c6f001a008c0898119006617dc0ad80350006010420f8c88808300cc2d285a324f5000e60d81f9000500d62d1884e806700cc01a80e90082013c011827f001a01dc08681190a8e117c02685dd07d2160c2c5876b04fa088405e81772532221c20f805199b60b7c636404f801a01dc011810d023217dc2f785a3009d01360208033004600342fb85ef0b46002c03b876b25e1010601a803308be151c2d2800f083e01040a18762808300d420f8023001a16942d181191a4a148463792ed09a613ac6098c8910a6329a01ac023001a16942fb85ef0b4617d401a800f0226144429281d2806b008c01a8041006600342fb85ef0b46043403b804d0016013e3b582eb226501360208023006a309c019845f0a8e00342fb85ef0bea074c2ee837f09163a42020c0230232003201cc113184d00d6089800c8067024c011800d0bde046424340238126008c6618033001e00d41a58cbc806b00cc2d285a308cd00ce011800d0bde00cc6648381091500ce01185751985008e00685a50b0e160c2d1803306fe33240b5800d00660dfc664837319760df466280a1004631e2019c5a50b461f12018c5a30b4a03ea016c5ef0c41003601991cb001a0654887805500a200b42d281b303ee00d401885a300722fac5dd8bdf0aea42145fb831117c500e62fa83c70b4a00e46088ceb0aca0cfc0a0403989a600e464c85ff19cd00e626983590c5a18bc87e91510526421460440338b4600c401a84d3001a16942fb85f5008200cc5f58bd30aea4b9c5fb867d0a4a00e4362833f04122f8c92a8293267d00ce01a85a300620104269800d0b4a17dc2fa8033194615d4657852500720cfc1048c9b20c218b487e91430526))) (q (q (ReplayFast.packedGroup 6 0x9b417a8f9c8113074439086f118a609340e44087a2fe32fc09382af155636f402840838106151c1598093003e002c0e887210c3a1bc425786eb010e0ac425a85e30a76123404d86a110b5021e25782b3003e1bac2a3800b03a21c8430e91f10112152c46b88d922ba0142041c0830566007c0e8800b0e42187446e40838566007c0e8871f20a21c9c312931108be09b41f682b321de024a036c24d13060b9202bc05700da020c039c5af00e64132041c2b70b5e180403ecd530e6d01b612680170126015c03682b700fa0b5433c8511001e23dc1ce83f71c1e05e4070407d856e151c2b88eb908be13bc47b40738d461c8c2b885ca80db0934153813910d201b4236818f135d01b6153880e80af024c126801700ae02340f2849680af093400b85af00ae01b4285849a80db093400b8057127616bc171904d04561a8c39185cb0b9a13fc0d281730341015e55d8021073a2b34031826708fe009a017d19b0e3e4144081872a803b024c00dc2ab00ae01b400e8073005e154c2b6801a805f007403680730642182c02b81f705560b7405885251eee0624333866522a6454403e8ff11cba020c01782291bb901f66788c6f00f237748c38fa4803b01b4007860b0a824c0c0318249010e01f4439808b012231bc05f801d0dd20c8c2018714817f09fc0d5406d80ae25fc05f806d00ce24e205fc4471f1a02fc30a9302817f111c7c6845f135a0fb44bf862b07ea015c03682ab018202fc42180d9060221141ff8f9b0056065c0c980c31c8e11042c682af0476047c6a384f51d722eca061c2ab07fe034403d40c183460c0449c40bf92c22da48f38b648173024c2a1807a816f3aac4708911119634f448940118022464a001c003053102b600186aa8157000c19240a980060a52051c00314a1028600188a88137000c06d409980061cc2043c0030f45021600190708103000c8cb407b8006423a03cc003040d01de09e8ce2808712441198043206d01be0f288c8804f01bc00d80270126000c00b82ab009214fc528805080df014400d8711149e172c00d849f0092009c03186f50e221a842a380930af61c7c828887f0189009e00d806f00ee012424f87450a7e009c0e583170efa01ec0f28079109501ee00185e301721a840f5835509c901e6001849f009214fc0138a4f01261e8c1158883110e10a43bd4077803601bc03b83651062293c24f8745009202e4350921309d21a842a3839d0b9e1c9c312857707da1d34055872908be0bec41e4077803601bc24f804903960c5c29f80270e8a014400180b90d42078c274802b06aa0e940718dbc80df209400d800f1072024c0018049149e110c00b853f0f4620f4533882680d708ac462401b80d6003c016801b00de03a4040802100f201ec03b40798042143c221807720a608741ee80788103006c00b802d001e01ac03780e90a1e0084042919b0e4242d48d9808124ea41340f289ec810300840404085805a0084035801b001e020403dc00f0a1e16bc2e58721216a49d450c406f81d6143c00b807b03ee48643228127010216bc2e587210e3e1cac8d990510d320a3422182b900de079455d4081802e03ac156850f0886173c538872113b6079485a91b3020e28f203dc07b004201de221850f00ee35f203dc0eb0042143c2d785cb0e561c7c828872123660c3c054805125ba01ec82689ec80f7187405189b480f316bc2e5872b0d661c7c34c905100de25cc3da9289181608940a9407793b618744c040718656032a035c00f005a006c187844300a23d34075850f004217243908a4b15d61b7456f840d084a03a496e86cd153900b600d800f00d600b4435406b802e01ac580844300ee262c5ce8b1f08be01c203bc01715ca1bd402840718a8e01442778ae480d701ac3dd89e3146a0adc2218d5f173a2c7c0b283dd0422054a035c06b053d01be6b18ddb007a08c42d782591b6a414c15b8b9d1a0a028c84d83dd0422059426e81c101ba034c40b406b80de262c221806b0e421c7c39591b320a232fc5228103159901be0f2801680d746f4551401b803e106400d806f001e01c4035801f114e34e443c85111eae024c001860b057e257a035c06b00e216bc00f801b001e117c6ed85cd114e1c9c38f86250d321444049860b0912228c1f6846308c23c642bb82110bfa15fc0c680c680e3007c435801b80de01ac2e2800f0162149400d87e5003e23ac00182ab09e203a40ad809301b60efc1de82c480df1bac049800300de01cc28480670c160aa4035807123361c8485a807900f63ba400180e90a12007c03b8a8e80f7000c2f380730c160aa40ad8207060101e6001806f0a12019c03880730c1601e4074934510e60abc3748eb908be100c2444079800601bc284806700e2466c39090b500e601ac00f91ad148a01de4388da680e7000c284860b0552150c03d9071012e224452888671ca206dc104407180de01ac001801f152216bc28480670b961c8430582a910e60abc0928acd00a204e43ba8485025101be00f88a700da019c00f886b23361c8441691b30c1600d4145887880db000c284406b803e235200dc5c500360464036401b8b8a01bc1b28c6f24b6006c086806a80df044c058806d8a4a006a035c2dd1cea3ccc7648f9302c20604971866480d311b409d897c80b7182c04940598a72127c8ed91fd06ad) (ReplayFast.packedGroup 6 0xe1c0044007800e2582033c00701f10186003896680b3001c5d74057800e193a029c0071075013e0038a00809b001c4d0404b800e2752024c0071611011600389028067001c49c402f800e26ea016c00712ed009e00388c2804b001c46d4021800e245a00fc00712d5006e00380b31e26258200cc1dd0179005e0038a950a962a62008c45900a100364db8050801738948c8886080131e0c00740078022208c003800d03a21c8485a80110016002438f85c5104e005c4178837232202bc0d1848d014e2172005c019000e004400681d10e3e41443938625001620a441e85a9002e14fc418801f107248347a88f25055e0fb4339845f0035007e0038011104600340f280cf02da208200dca591bd2215406f40198bce001c15180bb002f00444164007800e20d4008c00d000e171400b88d5003200ec49981d10e3e414439386250e4246cc85a800b000e004447e89630b5207944af920d1ea2013c7924019800e005c049800d00160aac305801b12c61bac0418ee912bd005e049800d03a21c8485a80170556182c00d857b138a00bc02885e50ece03b41804017802e0ab403180490032014409c91cb02ad006602880170126018c02481af035a068c00681d10e4242d40058009014a006400f87910ee20c240bf88f72322232c02988dc803f08f4090401980c601240d681af06aa09242a085c50a4600643a48059004900662e285231b220d9402c8457037e05fc23e9048802f003400480170092007c02481a3001a074439090b5014a0064518401f803e04e4073401f854e1c748e44017812600342e280170472007c6c2831907ee282c8e4853f143a133c08584a30401007e00680090b8a148c00b82a7026a14d48e48174802f0f5c00681d10e4242d400b81a302f5005e0068017031614fc00681d10e3e002c2e285a9045623cc8d6841b222a1234004809f0ad1005e00588b100962312006c00d002e007c01680930556182c010857b00ce00bc1f58027076e0c040d1915511c900be033812b11b900b600680170126208c1f5802712fe20b2013c00f004e14440d1824522aa1a5c8d288f08043001c017401f801a001c00f8093006600b44bf8020803f00740064017803e07dc00b4021800e227200fc00d000e007c049802f0546179c3b3882c803f00340498007003e0084017c02d12fe1baa010c60b05463c4c2bd830100ce068c8aa88f11dd223ba00fc00711aa23742bd8044802f003416e8017003607943c088e912b6019c0268956802f003416e883d0e9e20940f28067009a20e2006c00d0042007c00b800d00ae018c0f2804903461c9449d802f118e27fc46f402f80c22324017807d051d01862d48e250046455202bc00d104620940eb8739107a040c6ce872b00fd00be039806e803f00bc00f8672805f20a400fc00d003e008646588e10042003c01385110715008600b80cd0346376c21f890a803f007c11588ac801b005c00385c511aa23ac01d80071222258c01782b7001a079447e401f80ae014200cc1d10e3e414403589e51409001e28580190042007c4848021000e210c00c806114e216bc2e58721236607948268aba80c30084421800703ca466c39091b3004203ac0038843003e00644c18eb908be078c030828314d5018600c904d11ed00860108061010e006447b402180a20744390801900c2001c416870100d2008450d8ab88043001c15681390bbe0abc010406995762d9c0f086e109c1018600380610bc614f4034807b012501a600c893b00c2001c0e88721236642d400c805100d22204156813313f101a600381d10e3e414400c930908be078c141882c80c300640348061126d01a600c8b670032002c0e887210de242d4949842323262862010c2e908be1cb40a24019800e01a404980190042002c2bc81a304720a94044854303c207741048095011e01441aa92fb039a04a403b4069811a00840e887210de201a471e800e811b006401081d10e4202248d990b5000e20e40088900811312bc00380190112008400581d10e42068c348830b00a2078c8748095036d0226003844b000e079404680190042002c41e88291b26209a034c069003200840e88721216a1bc400580070a86022404a80a1010e02c41ce81e306aa0e648e880ab07f2123425984232326209a058c06910610286034802103a21c9c31287210016001c2a1883904ae20f2044c08900d200840e887210de2002c003809301fe0c2c94988388113001c03480930a860fdc1e1839d106101a60039219000e03bc0788093012e0ab40ab854307ee424c18983c3145e078c7094019812602840448021000e01440f18007010e01a40ef801881430974003408d8bc602e400340898042002c0e887210de22364949830b0e02001c24889fd0e4e18942a1825710bd01a60e880690e4e189400585430056025442d839d0ac20f0c2cd83ed214a1a82034c39910b5006600c8543073a0d5403489f7011e0732043c1e5000d020e15580a0800f0acc00f81d10e421c04378800b000e49c450d91f0800f0acc00f827f095e0acc00f86eb0106074439091b3000e0c6c78f88af0112021c45540898566007c78f8c60800f0acc00f8f1f0112318400340898566007c25785c5001606cc7d1851f0b82074439086f1096a125424684bb0e4e18940de80890cea481c27e85471a1e)) (q (ReplayFast.packedGroup 6 0x2352002c005001a009400c82b7000213fc89288d7007600e425d86ef20a206e41b64005801a009400c82b70b6a000427f88c9046e006c46a90db224a236446b8005119d006e00c80078456001c4554019808a0034012800109fe024c712808b00d6013434a868f07da117c03f862520a23d448578281008607a4015401784560112006c09f001a08ac00f88ac801b024c010800100b613fc0038011001a005c1528035015224cc0188936802f23dc03980a4802301cc0538822801b024c010805b00e627fc005c04b010a0132003c0930042000402d80410a82001c04088230096209c41b801d0aa2361a003c001008200bc02d8063000602240df800d222e007c10240018126005c02c8011004a00040d18007001600d4416400b812e169c030801f0032002a003c0970b1a016403c8007010a0ab4422815b266a025404e400b80b2002c347905115aa180a00cc01f0106025c00f858d00b2021404640178002005c8e44011804a007c0138010802f011c02a809c8023024c04b80570002068c012801111aa449446b4011808a024c04b858d06da02244114007812e16340444001804a001c00080690a0212bc049805900ea028c014803e801301ac0494007800e02ac0048745004a000400680170022006c4b688ce802f000400f80a112da2392008c0231b3a03a439c869b0126375402c806101ea325c0474009800e20d4367844b1265001e055804f000200cc032896d0099000604980970b26009400f8001055e021c008809a800300dc0038093012e16340308059003e000401a80850092406420f8ea70e5e025403b8bff001100060498037000e025c02b8061004a007c00b8019037e00347d790490456024404c80f7083a1d840004019812e163c02b808b00d60f8400c4037800e024c04b8057004a007c01b882d00f6022c00b83ed04561812003c093012e015c0128745006e024c02c806100ce14fc0128051056e016403080670a7e025c2d38025003e001c045806b0aa204da028c2af012e164c00f806f00a2004402e40ab80ae025c04940a7810a233a003c093000e29ba038c18d00e100fe46b8033117e38cc01f8954814b0214413409f803e014a007d187001d0256089809480b7016c04a402d805a025204ec061001100fe030803e8137209415b804a813322fc1158032806f00dc00e870b07da022a04ac095012501b60458092802f005c05b405d802e01b2003c05d000d025e5078006812b085c0034091802e215a047c1d5000d023600b8982811737f400340898a9a001a043c0170f95020e00b81ba80fb005c755407b9dc2001a03bcb75000d01d65c4800680df005c440406ba1c6001a033d1f5000d0186224800680b7175400340598c0e001a02bc5bd000d014e00b88e080a3005c525404f802e2442026c0171211012e00b88288093005c1694045802e232a021c0171229010628a8006807714640034033802e244a017c51b000d00b62eb80068057005c4794029926a112c41b40238b6a008a013c01710de232a00cc53b003100964ad8021927620f4003801711ba4384478860712320084482819d0189008604c8f1312c5007e0e18006803b16c42d989428037019446b401780ea001a008c07d2279003601b813f12d1001e0128053000e00740084007800e00340194007802e006c00f8011004e0114019806b008614fc003401b802202940494017802200cc02d80828023014c019802b0022006c0274011805600a4008800d046600b400b8021009a019c04a8c7d005e151c2d98d43147100861158020802f00ac00b402d807600ae00880250896068c8c8868f22b236ac44840298022007c02b8025055a150c03180970466001c049802903460822014d021097209940344011808a0036008800c800b025400285470b71006e115802c8033025460040118be2004429d801a801b01f400685e70136004402b4017809608ac024400d802202d4006808f00a2027c1f48a20801b004405a8017054e07ac396878d0056071c006401780f6023404f401180fa0a9c0ab80170122022c008808700fe0062008c00d002201ec06b4017814e010400381e5003e124403e805900de37e45128077055e00a4028809f08be102c8fc8d61004a08c400b402980ee0abc03e806f03ba1dd46fc81e5003e01641c690f11c360b24030808907ca00a400685910b36035c96884fc80ef01bc0f2801f00fa016415382a10b3e027c0088029071a117c74a806080df01f4153860d0102080c0ab402983ba0a9c0f28df9013e00448788f9b07ca00a42538e9b0999010602082a70bce01f405592790c1a01fc043815701160062020c2a700fa02ac6fc804107ca027c2cf807b00ee0a843a480d701220272020c07d03ba1dd415380bd00de01042cf859d048208fc39681fd013e1e2417640ab80fa0a9c028800d0022166c182854101ae1d241f784ce80a301f402840a780fa2242052c0a500ea014a052c0e905560554439860b0ef24582051c4ff0d1647042df88ed0a0223aa050c06511d9008e93a82b70045003e1b4800e80a3116c028409f88ba014204ac39d00a1023e1d08050811b0e8c0284089873e0142043c46b00a101fe236805080fb04e4028407b8826014203bc41500a101ce2f2805080df0a8c0c3406b80a6024c15580a300a101a6286800e8013) (q (ReplayFast.packedGroup 3 0x14000805b09fe0094003800300fa0104019804b0012021c789804c8013002c3fd4003804a014c2da800109fe0024001870b00170fb4036400380020094025805b0a96000c021400980b6021c2f3800a800f0014000805b000e08ac4568093001201fc41280ad11c9001e01284ff046216d415b800705c24a0460f8af50d5e1ac4356805f216a1a6c363905124ea37546ce803d02de03242ac92c500e2442c009862d04ea10bc219861f09260bdc007803b005e2572003c231056e16d402d802d09fe024c004848b08be0fb412a86230e164a740b0855700290016006802500320014856845f0011001600c8005000e) (ReplayFast.packedGroup 0 0x100b6000c00280111155001600b8003803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32830 : (runProg 6 (evenMask 217) (s32830,get4 s32830 0) p32830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h24 h28 h30 h42 h46 h56 h64 h76 h80 h84 h85 h90 h99 h106 h107 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u88 := (R u24 Z1182 24)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s32830 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4598 u107 107),(R Z7762 u28 28),(R u1 Z4 1)⟩,⟨(R u85 Z1110 85),(R Z5350 u90 90),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z2078,Z6032,Z2078,Z2078⟩,⟨(R (R Z3233 u61 61) u64 64),Z6887,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4980 u14 14) u38 38),Z247,Z247⟩,⟨Z1427,(R Z5484 u45 45),Z1427,Z1427⟩,⟨Z2497,(R Z6374 u99 99),Z2497,Z2497⟩,⟨Z3531,Z7048,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5111 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),(R Z5642 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2667 56),(R Z6640 u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3803,(R Z7255 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u14 14),(R Z5211 u38 38),(R (R (R Z779 u8 8) u12 12) u14 14),(R (R (R Z779 u8 8) u12 12) u14 14)⟩,⟨Z1864,(R Z5807 u107 107),Z1864,Z1864⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6772 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4161 u20 20) u48 48) u84 84),(R (R Z7471 u80 80) u99 99),(R (R (R Z4161 u20 20) u48 48) u84 84),(R (R (R Z4161 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4904 u14 14) u20 20) u84 84),(R Z7801 u99 99),(R u65 Z26 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u42 Z2151 42),Z6138,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3328,Z6912,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5011 u14 14) u38 38) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1496,(R Z5513 u45 45),Z1496,Z1496⟩,⟨(R u121 Z2541 121),Z6428,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7132 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1759 u106 106),(R (R Z5679 u107 107) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2716 u84 84),Z6688,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3859,(R Z7276 u99 99),Z3859,Z3859⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5245,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1911,(R Z5841 u48 48),Z1911,Z1911⟩,⟨(R u121 Z2964 121),Z6800,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4211 u38 38),(R Z7527 u28 28),(R Z4211 u38 38),(R Z4211 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4922 u14 14),Z7844,(R u1 Z45 1)⟩,⟨(R u121 Z1280 121),(R Z5423 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z6222,Z2250,Z2250⟩,⟨Z3380,(R Z6961 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5069 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1571,(R (R Z5558 u107 107) u127 127),Z1571,Z1571⟩,⟨Z2596,(R Z6546 u28 28),Z2596,Z2596⟩,⟨Z3647,Z7163,Z3647,Z3647⟩⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1819,(R Z5704 u127 127),Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z6725,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3915,(R (R Z7355 u28 28) u99 99),Z3915,Z3915⟩⟩,⟨⟨Z932,(R Z5286 u45 45),Z932,Z932⟩,⟨(R Z1971 u110 110),Z5960,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),(R Z6844 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4315,(R Z7596 u28 28),Z4315,Z4315⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4952 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1373,Z5448,Z1373,Z1373⟩,⟨Z2418,(R Z6316 u80 80),Z2418,Z2418⟩,⟨Z3446,(R Z7016 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5089 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5600 u38 38) u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2634,Z6594,Z2634,Z2634⟩,⟨Z3718,(R Z7198 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5181 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1835,(R Z5739 u38 38),Z1835,Z1835⟩,⟨Z2864,Z6746,Z2864,Z2864⟩,⟨(R (R Z4121 u20 20) u84 84),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨(R u85 Z1054 85),(R (R Z5320 u48 48) u90 90),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u71 Z2012 71),Z6000,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3123,(R Z6865 u99 99),Z3123,Z3123⟩,⟨(R Z4434 u107 107),(R (R Z7741 u28 28) u99 99),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4618 u107 107) u127 127),(R Z7768 u28 28),(R u1 Z12 1)⟩,⟨(R Z1128 u88 88),(R (R Z5355 u45 45) u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2082 u120 120),(R Z6074 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3303 126),Z6893,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R Z4991 u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1447,(R Z5490 u48 48),Z1447,Z1447⟩,⟨(R (R Z2504 u80 80) u110 110),Z6386,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3547,(R Z7074 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5116 u20 20) u38 38) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1706 u99 99),(R Z5652 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2674,(R Z6650 u99 99),Z2674,Z2674⟩,⟨Z3823,Z7262,Z3823,Z3823⟩⟩,⟨⟨(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48),(R Z5221 u127 127),(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48),(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48)⟩,⟨(R Z1869 u99 99),(R (R Z5817 u45 45) u48 48),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u121 Z2952 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7479 u80 80),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4908 u14 14) u20 20) u84 84),Z7813,(R u65 Z33 65)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R (R Z5396 u45 45) u90 90) u127 127),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2196,Z6162,Z2196,Z2196⟩,⟨Z3339,Z6916,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5053 u14 14) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1541 126),(R Z5521 u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6436,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7145 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5136 u20 20) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1764 u106 106),(R (R Z5686 u45 45) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6698,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3863,Z7283,Z3863,Z3863⟩⟩,⟨⟨Z882,(R Z5251 u48 48),Z882,Z882⟩,⟨(R Z1921 u69 69),(R (R Z5846 u48 48) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z3019 57),Z6810,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4231,(R Z7548 u99 99),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4926 u14 14) u38 38),Z7851,(R u65 Z65 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5431,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2287 76),(R Z6236 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3386,(R Z6993 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1581,(R Z5568 u48 48),Z1581,Z1581⟩,⟨Z2607,(R Z6562 u28 28),Z2607,Z2607⟩,⟨Z3656,Z7168,Z3656,Z3656⟩⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5166 u20 20) u45 45) u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1823,(R (R Z5721 u38 38) u107 107),Z1823,Z1823⟩,⟨(R u56 Z2826 56),Z6731,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z3947 u48 48),(R Z7379 u99 99),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩,⟨⟨(R Z941 u20 20),(R Z5293 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R (R Z3092 u58 58) u64 64),Z6848,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨Z4347,(R Z7613 u99 99),Z4347,Z4347⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4957 u14 14) u107 107),Z141,Z141⟩,⟨Z1378,(R (R Z5455 u38 38) u107 107),Z1378,Z1378⟩,⟨(R Z2427 u45 45),(R Z6328 u80 80),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3472,Z7023,Z3472,Z3472⟩⟩,⟨⟨Z440,(R (R (R Z5095 u20 20) u48 48) u84 84),Z440,Z440⟩,⟨(R Z1654 u88 88),(R Z5604 u38 38),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2644,(R Z6604 u99 99),Z2644,Z2644⟩,⟨Z3756,Z7210,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1842,(R (R Z5752 u38 38) u127 127),Z1842,Z1842⟩,⟨(R (R Z2875 u120 120) u127 127),Z6750,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7453 u80 80),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨(R u85 Z1064 85),(R Z5327 u90 90),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),Z6871,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4447,(R Z7746 u28 28),Z4447,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4635 u45 45),(R Z7778 u99 99),(R u1 Z16 1)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5362 u90 90) u127 127),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u57 Z2099 57),Z6082,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨Z290,(R Z4997 u14 14),Z290,Z290⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5498 u127 127),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6400,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7088 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5121 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1735 u38 38),(R Z5657 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2683 56),Z6664,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3829,Z7267,Z3829,Z3829⟩⟩,⟨⟨(R u1 Z827 1),(R Z5228 u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1897 u45 45),(R (R (R Z5822 u45 45) u48 48) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2956 121),(R Z6787 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4182 u20 20) u84 84),(R Z7483 u80 80),(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4913 u14 14) u20 20) u45 45) u84 84),(R Z7825 u99 99),(R u1 Z37 1)⟩,⟨(R u57 Z1239 57),(R (R Z5401 u48 48) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z6178,Z2204,Z2204⟩,⟨Z3353,Z6931,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5060 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1554,Z5530,Z1554,Z1554⟩,⟨Z2576,Z6444,Z2576,Z2576⟩,⟨Z3616,Z7151,Z3616,Z3616⟩⟩,⟨⟨Z628,(R (R (R (R Z5141 u20 20) u38 38) u48 48) u84 84),Z628,Z628⟩,⟨Z1771,Z5693,Z1771,Z1771⟩,⟨(R u85 Z2755 85),Z6710,(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3875,Z7287,Z3875,Z3875⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5260 u38 38) u45 45),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,Z5855,Z1953,Z1953⟩,⟨(R u57 Z3029 57),Z6814,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4259 u90 90),(R Z7588 u28 28),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4936 u14 14) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R Z5436 u48 48),Z1358,Z1358⟩,⟨Z2334,(R Z6268 u99 99),Z2334,Z2334⟩,⟨Z3424,(R Z6998 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1600,(R Z5580 u127 127),Z1600,Z1600⟩,⟨Z2612,Z6572,Z2612,Z2612⟩,⟨Z3666,Z7183,Z3666,Z3666⟩⟩,⟨⟨Z695,(R (R (R (R Z5171 u20 20) u45 45) u84 84) u127 127),Z695,Z695⟩,⟨Z1827,(R (R Z5727 u38 38) u45 45),Z1827,Z1827⟩,⟨(R u56 Z2830 56),(R Z6738 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R (R Z4050 u14 14) u20 20) u84 84),(R Z7406 u80 80),(R (R (R Z4050 u14 14) u20 20) u84 84),(R (R (R Z4050 u14 14) u20 20) u84 84)⟩⟩,⟨⟨Z961,Z5308,Z961,Z961⟩,⟨(R u7 Z1987 7),Z5976,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3102,Z6853,Z3102,Z3102⟩,⟨(R Z4387 u107 107),Z7623,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4966 u14 14),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1385,(R (R Z5463 u38 38) u127 127),Z1385,Z1385⟩,⟨(R Z2449 u107 107),(R Z6342 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3495,Z7030,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1659,(R (R Z5624 u107 107) u127 127),Z1659,Z1659⟩,⟨Z2657,Z6624,Z2657,Z2657⟩,⟨Z3776,Z7219,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z725 7),(R Z5196 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1856,(R (R Z5794 u45 45) u107 107),Z1856,Z1856⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z6757 u99 99),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,⟨(R (R Z4138 u20 20) u84 84),(R Z7463 u80 80),(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5333 u48 48) u90 90),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),Z6016,(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨(R u126 Z3201 126),Z6878,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨Z4506,(R (R Z7751 u28 28) u99 99),Z4506,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4671 u48 48) u127 127),Z7792,(R u65 Z21 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R (R Z5372 u38 38) u90 90) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6102,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3324,(R Z6902 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z5004 u14 14) u38 38) u45 45),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1484 85),(R Z5508 u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u57 Z2524 57),Z6418,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,(R Z7100 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1750,(R (R Z5672 u45 45) u107 107),Z1750,Z1750⟩,⟨Z2700,Z6674,Z2700,Z2700⟩,⟨Z3837,(R Z7272 u99 99),Z3837,Z3837⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5234 u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1902,(R (R Z5834 u45 45) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2960 121),(R Z6791 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4191 u90 90),(R Z7522 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4917 u14 14) u20 20) u84 84),(R Z7829 u99 99),(R u1 Z41 1)⟩,⟨(R u121 Z1274 121),(R (R Z5417 u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨Z3372,(R Z6941 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5065 u20 20) u45 45) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1564,(R Z5538 u38 38),Z1564,Z1564⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6536 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3635,(R Z7155 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z635,(R (R (R Z5146 u20 20) u38 38) u84 84),Z635,Z635⟩,⟨Z1789,Z5698,Z1789,Z1789⟩,⟨(R u126 Z2803 126),(R Z6716 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3883,Z7292,Z3883,Z3883⟩⟩,⟨⟨(R Z915 u90 90),(R Z5281 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1962,(R Z5868 u127 127),Z1962,Z1962⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4283 u45 45) u90 90),(R Z7592 u28 28),(R (R Z4283 u45 45) u90 90),(R (R Z4283 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4940 u14 14) u90 90),Z88,Z88⟩,⟨(R Z1365 u28 28),(R Z5443 u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u110 110),Z6286,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3430,(R Z7009 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u127 127),Z5592,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2623,Z6584,Z2623,Z2623⟩,⟨Z3691,(R Z7193 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5176 u20 20) u48 48) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1831,(R (R Z5732 u38 38) u48 48),Z1831,Z1831⟩,⟨(R u56 Z2834 56),Z6742,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R Z4075 u14 14),(R Z7418 u80 80),(R Z4075 u14 14),(R Z4075 u14 14)⟩⟩,⟨⟨Z969,(R Z5315 u90 90),Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z5992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3118,Z6859,Z3118,Z3118⟩,⟨(R Z4419 u127 127),(R Z7733 u28 28),(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4973 u14 14),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1390,(R Z5479 u107 107),Z1390,Z1390⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6362 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3503,Z7039,Z3503,Z3503⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5107 u20 20) u45 45) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z5631 u45 45) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u99 99),(R Z6632 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3784,Z7224,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5207 u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1860,(R (R Z5800 u48 48) u107 107),Z1860,Z1860⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4146 u20 20) u38 38) u84 84),(R Z7467 u80 80),(R (R (R Z4146 u20 20) u38 38) u84 84),(R (R (R Z4146 u20 20) u38 38) u84 84)⟩⟩,⟨⟨(R u24 Z1088 24),(R (R Z5341 u38 38) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2069,Z6024,Z2069,Z2069⟩,⟨(R u126 Z3208 126),Z6883,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4539 u38 38),(R Z7757 u28 28),(R Z4539 u38 38),(R Z4539 u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4602 u107 107),(R Z7764 u28 28),(R u1 Z5 1)⟩,⟨(R u85 Z1112 85),(R (R Z5351 u90 90) u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z2079 u120 120),Z6046,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6888,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4983 u14 14) u45 45),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u76 Z1430 76),(R Z5486 u45 45),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2501 u110 110),Z6378,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3534,Z7049,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5113 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1695 65),Z5643,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R Z6642 u99 99),Z2668,Z2668⟩,⟨Z3805,(R Z7256 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48),(R Z5213 u107 107),(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48),(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48)⟩,⟨(R Z1866 u99 99),(R (R Z5810 u107 107) u127 127),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u121 Z2949 121),Z6773,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4162 u20 20) u48 48) u84 84),(R (R Z7472 u80 80) u99 99),(R (R (R Z4162 u20 20) u48 48) u84 84),(R (R (R Z4162 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4905 u14 14) u20 20) u84 84) u90 90),Z7810,(R u65 Z27 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6142 u99 99),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3333,Z6913,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5023 u14 14) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1530 126),(R Z5514 u48 48),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6430,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7135 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5132 u20 20) u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1760 u106 106),(R (R Z5680 u45 45) u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6690,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3860,(R Z7277 u99 99),Z3860,Z3860⟩⟩,⟨⟨Z864,(R Z5246 u127 127),Z864,Z864⟩,⟨Z1914,(R (R Z5842 u48 48) u127 127),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6802,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4218 u107 107),(R Z7529 u28 28),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4923 u14 14),Z7845,(R u65 Z62 65)⟩,⟨(R Z1282 u90 90),(R Z5424 u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2256 42),Z6224,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5071 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1572,(R (R Z5559 u45 45) u48 48),Z1572,Z1572⟩,⟨Z2598,(R Z6550 u28 28),Z2598,Z2598⟩,⟨Z3649,Z7164,Z3649,Z3649⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1820,(R Z5707 u127 127),Z1820,Z1820⟩,⟨(R u126 Z2818 126),Z6726,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3923,(R Z7357 u28 28),Z3923,Z3923⟩⟩,⟨⟨Z935,(R Z5288 u45 45),Z935,Z935⟩,⟨(R Z1974 u110 110),Z5962,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6845 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4317,(R Z7605 u99 99),Z4317,Z4317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4953 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1375,Z5450,Z1375,Z1375⟩,⟨Z2420,(R Z6318 u80 80),Z2420,Z2420⟩,⟨Z3469,(R Z7017 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5090 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,(R (R Z5601 u38 38) u48 48),Z1633,Z1633⟩,⟨Z2635,Z6596,Z2635,Z2635⟩,⟨Z3719,(R Z7199 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1836,(R Z5741 u38 38),Z1836,Z1836⟩,⟨(R (R Z2872 u120 120) u127 127),Z6747,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨(R (R Z4122 u20 20) u84 84),(R (R Z7448 u28 28) u80 80),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨(R u85 Z1056 85),(R Z5321 u90 90),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u71 Z2013 71),(R Z6002 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6866 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R Z4435 u107 107),(R Z7743 u28 28),(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4619 u107 107) u127 127),(R Z7769 u99 99),(R u1 Z13 1)⟩,⟨Z1129,(R (R Z5356 u48 48) u90 90),Z1129,Z1129⟩,⟨Z2083,(R Z6076 u99 99),Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z6894 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z287,(R (R Z4993 u14 14) u107 107),Z287,Z287⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z5492 u48 48),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6390,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3548,(R (R Z7075 u80 80) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1712,(R (R Z5654 u38 38) u107 107),Z1712,Z1712⟩,⟨(R u56 Z2677 56),(R Z6652 u99 99),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3826,Z7263,Z3826,Z3826⟩⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨Z1870,(R (R Z5818 u45 45) u48 48),Z1870,Z1870⟩,⟨(R u121 Z2953 121),(R Z6784 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4171 u20 20) u84 84),(R Z7480 u80 80),(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4909 u14 14) u20 20) u84 84),(R Z7818 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5397 u48 48) u90 90),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2197,Z6164,Z2197,Z2197⟩,⟨Z3341,Z6919,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1542 126),(R Z5523 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2550 121),Z6438,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z7147,Z3613,Z3613⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1767,(R Z5689 u48 48),Z1767,Z1767⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6700,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,⟨Z3864,Z7284,Z3864,Z3864⟩⟩,⟨⟨(R Z887 u20 20),Z5252,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u69 69),(R Z5848 u48 48),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3020 57),(R Z6811 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4239,Z7561,Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4929 u14 14) u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5432 u38 38),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),Z6244,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3388,(R (R Z6994 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1582,(R (R Z5571 u48 48) u127 127),Z1582,Z1582⟩,⟨Z2608,(R Z6564 u28 28),Z2608,Z2608⟩,⟨Z3661,Z7170,Z3661,Z3661⟩⟩,⟨⟨Z683,(R (R (R Z5167 u20 20) u45 45) u84 84),Z683,Z683⟩,⟨Z1824,(R (R (R Z5724 u38 38) u107 107) u127 127),Z1824,Z1824⟩,⟨(R u56 Z2827 56),(R Z6733 u80 80),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3967,Z7393,Z3967,Z3967⟩⟩,⟨⟨(R Z942 u20 20),(R Z5294 u48 48),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5970 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6849 u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4371,(R Z7614 u99 99),Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4960 u14 14),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1379,(R (R Z5456 u38 38) u45 45),Z1379,Z1379⟩,⟨Z2429,(R Z6332 u80 80),Z2429,Z2429⟩,⟨Z3475,Z7025,Z3475,Z3475⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z5096 u20 20) u84 84),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5607 u38 38) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2646,Z6610,Z2646,Z2646⟩,⟨Z3757,Z7211,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5188 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1843,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1843,Z1843⟩,⟨(R (R Z2876 u120 120) u127 127),Z6751,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z4130 u20 20) u84 84),(R (R Z7454 u80 80) u99 99),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨(R u85 Z1067 85),(R Z5328 u90 90),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z2024 u99 99),Z6010,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3197 126),Z6874,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4467 u127 127),(R Z7747 u28 28),(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4647 u45 45) u127 127),Z7782,(R u1 Z17 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6086,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨Z291,(R Z4998 u14 14),Z291,Z291⟩,⟨(R u85 Z1475 85),(R Z5502 u127 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2515 57),(R Z6410 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,Z7090,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5122 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1739,(R Z5659 u38 38),Z1739,Z1739⟩,⟨(R Z2690 u20 20),Z6666,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3830,Z7268,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R Z5828 u45 45),Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R Z6788 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4183 u20 20) u84 84),(R Z7484 u80 80),(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4914 u14 14) u20 20) u48 48) u84 84),(R Z7826 u99 99),(R u1 Z38 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6184,Z2207,Z2207⟩,⟨Z3355,(R Z6933 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5061 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1555,(R Z5531 u127 127),Z1555,Z1555⟩,⟨(R (R Z2581 u54 54) u58 58),Z6446,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3619,(R Z7152 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z629,(R (R (R Z5142 u20 20) u38 38) u84 84),Z629,Z629⟩,⟨Z1773,Z5694,Z1773,Z1773⟩,⟨(R u85 Z2761 85),Z6713,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3880,Z7288,Z3880,Z3880⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5261 u38 38) u48 48),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z5856 u127 127),Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6815,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4263 u90 90),(R Z7589 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4937 u14 14) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1361,Z5437,Z1361,Z1361⟩,⟨Z2336,Z6272,Z2336,Z2336⟩,⟨Z3425,(R Z6999 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1601 u127 127),(R Z5587 u38 38),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2613,(R Z6574 u99 99),Z2613,Z2613⟩,⟨Z3670,Z7185,Z3670,Z3670⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z5172 u20 20) u48 48) u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1828,(R (R Z5728 u38 38) u45 45),Z1828,Z1828⟩,⟨(R u56 Z2831 56),Z6739,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R (R Z4051 u14 14) u20 20) u84 84),(R (R Z7413 u28 28) u80 80),(R (R (R Z4051 u14 14) u20 20) u84 84),(R (R (R Z4051 u14 14) u20 20) u84 84)⟩⟩,⟨⟨(R Z964 u84 84),(R Z5309 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3114,(R Z6856 u99 99),Z3114,Z3114⟩,⟨(R Z4391 u45 45),Z7627,(R Z4391 u45 45),(R Z4391 u45 45)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4967 u14 14),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1386,(R (R Z5473 u45 45) u107 107),Z1386,Z1386⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6348 u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5102 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R (R Z5625 u45 45) u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u99 99),Z6626,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3778,(R Z7220 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5197 u38 38) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1857,(R (R (R Z5795 u45 45) u107 107) u127 127),Z1857,Z1857⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6758,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7464 u80 80),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨(R u85 (R Z1074 u69 69) 85),(R Z5335 u90 90),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z2058,Z6018,Z2058,Z2058⟩,⟨(R u126 Z3203 126),Z6879,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R Z4518 u38 38) u107 107),(R (R Z7752 u28 28) u99 99),(R (R Z4518 u38 38) u107 107),(R (R Z4518 u38 38) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4679,Z7793,(R u65 Z22 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6114,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3325,Z6904,Z3325,Z3325⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z5005 u14 14) u38 38) u48 48),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1485,Z5509,Z1485,Z1485⟩,⟨(R u57 Z2525 57),(R Z6422 u99 99),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3575,Z7103,Z3575,Z3575⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5127 u20 20) u38 38) u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1751,(R (R Z5673 u48 48) u107 107),Z1751,Z1751⟩,⟨Z2706,Z6680,Z2706,Z2706⟩,⟨Z3840,(R Z7273 u99 99),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z851 65),Z5235,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R (R Z5837 u45 45) u127 127),Z1903,Z1903⟩,⟨(R u121 Z2961 121),(R Z6792 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4195,(R (R Z7524 u28 28) u99 99),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4919 u14 14) u20 20) u84 84),(R Z7831 u99 99),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),Z5419,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6208 u99 99),Z2242,Z2242⟩,⟨Z3373,(R Z6942 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1566,(R (R Z5541 u38 38) u127 127),Z1566,Z1566⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6538 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3642,(R Z7156 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z638,(R (R (R (R Z5147 u20 20) u38 38) u84 84) u127 127),Z638,Z638⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨(R u126 Z2806 126),Z6718,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3884,(R Z7302 u80 80),Z3884,Z3884⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5283 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u57 Z3034 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4289 u90 90),(R Z7593 u28 28),(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1368,(R Z5445 u107 107),Z1368,Z1368⟩,⟨(R Z2345 u110 110),Z6292,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,Z7012,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u127 127),Z5594,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2625,Z6586,Z2625,Z2625⟩,⟨Z3696,(R Z7194 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1832,(R (R Z5734 u38 38) u48 48),Z1832,Z1832⟩,⟨Z2836,Z6743,Z2836,Z2836⟩,⟨(R (R Z4078 u14 14) u38 38),(R Z7421 u80 80),(R (R Z4078 u14 14) u38 38),(R (R Z4078 u14 14) u38 38)⟩⟩,⟨⟨(R u85 Z1050 85),(R (R Z5316 u38 38) u90 90),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3119,Z6860,Z3119,Z3119⟩,⟨Z4421,(R Z7737 u28 28),Z4421,Z4421⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4975 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1391,(R (R Z5480 u107 107) u127 127),Z1391,Z1391⟩,⟨Z2485,Z6366,Z2485,Z2485⟩,⟨Z3505,Z7040,Z3505,Z3505⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5108 u20 20) u48 48) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5634 u48 48),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2664 u99 99),(R Z6634 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3789,(R Z7249 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z749 71),Z5208,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1861,(R (R (R Z5801 u48 48) u107 107) u127 127),Z1861,Z1861⟩,⟨(R u57 Z2941 57),Z6762,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z4147 u20 20) u38 38) u84 84),(R (R Z7468 u80 80) u99 99),(R (R (R Z4147 u20 20) u38 38) u84 84),(R (R (R Z4147 u20 20) u38 38) u84 84)⟩⟩,⟨⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R Z5344 u45 45) u90 90),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨Z2071,Z6026,Z2071,Z2071⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6884,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,⟨(R (R Z4590 u45 45) u107 107),(R Z7759 u28 28),(R (R Z4590 u45 45) u107 107),(R (R Z4590 u45 45) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4603 u107 107),(R Z7765 u28 28),(R u1 Z6 1)⟩,⟨Z1119,(R (R Z5352 u38 38) u90 90),Z1119,Z1119⟩,⟨(R Z2080 u120 120),(R Z6062 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6891 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4987 u14 14),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u76 Z1439 76),(R (R Z5487 u45 45) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6380,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3545,Z7051,Z3545,Z3545⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1703 65),Z5648,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2671 56),(R Z6644 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3806,(R Z7258 u99 99),Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u48 48),(R Z5214 u45 45),(R (R (R Z782 u8 8) u14 14) u48 48),(R (R (R Z782 u8 8) u14 14) u48 48)⟩,⟨(R Z1867 u99 99),(R (R Z5813 u107 107) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2950 121),(R Z6779 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4166 u20 20) u84 84),(R (R Z7473 u80 80) u99 99),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4906 u14 14) u20 20) u84 84),Z7811,(R u65 Z31 65)⟩,⟨(R u24 Z1184 24),(R (R Z5393 u45 45) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6152,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3335,Z6914,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 Z1535 126),Z5515,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2544 121),Z6432,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,Z7140,Z3594,Z3594⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5133 u20 20) u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1762 u106 106),(R Z5681 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6694,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3861,Z7278,Z3861,Z3861⟩⟩,⟨⟨Z869,(R Z5249 u107 107),Z869,Z869⟩,⟨(R Z1919 u69 69),(R Z5843 u48 48),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4219 u107 107),Z7544,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4924 u14 14),Z7847,(R u65 Z63 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5425,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6226,Z2285,Z2285⟩,⟨Z3384,Z6967,Z3384,Z3384⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1574,(R (R Z5565 u45 45) u127 127),Z1574,Z1574⟩,⟨Z2602,(R Z6554 u28 28),Z2602,Z2602⟩,⟨Z3651,Z7165,Z3651,Z3651⟩⟩,⟨⟨(R Z649 u69 69),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1821,(R (R Z5719 u38 38) u107 107),Z1821,Z1821⟩,⟨(R Z2821 u120 120),Z6727,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨(R Z3931 u38 38),(R Z7360 u28 28),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩,⟨⟨(R Z938 u20 20),(R Z5290 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u110 110),Z5964,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,(R Z6846 u28 28),Z3071,Z3071⟩,⟨Z4319,Z7608,Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4954 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1376,Z5452,Z1376,Z1376⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6322 u80 80) u99 99),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3470,(R Z7018 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5091 u20 20) u38 38) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,(R Z5602 u38 38),Z1639,Z1639⟩,⟨Z2640,Z6600,Z2640,Z2640⟩,⟨Z3722,(R Z7200 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5183 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1837,(R Z5748 u38 38),Z1837,Z1837⟩,⟨(R (R Z2873 u120 120) u127 127),Z6748,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7449 u28 28) u80 80),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨(R u85 Z1058 85),(R Z5325 u90 90),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u71 Z2018 71),(R Z6004 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6867 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4437 u45 45),(R Z7744 u28 28),(R Z4437 u45 45),(R Z4437 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4627 u45 45),Z7772,(R u1 Z14 1)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5357 u90 90),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6078,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6895,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z288,(R (R Z4994 u14 14) u45 45),Z288,Z288⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5493 u48 48) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z6394,Z2507,Z2507⟩,⟨Z3550,(R Z7077 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5119 u20 20) u45 45) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u42 Z1714 42),(R (R Z5655 u38 38) u45 45),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u56 Z2678 56),Z6654,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3827,Z7264,Z3827,Z3827⟩⟩,⟨⟨(R u1 Z814 1),Z5223,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R Z5819 u45 45) u48 48),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z6785 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4174 u20 20) u84 84),(R Z7481 u80 80),(R (R Z4174 u20 20) u84 84),(R (R Z4174 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4910 u14 14) u20 20) u38 38) u84 84),(R Z7823 u99 99),Z35⟩,⟨(R u24 (R (R Z1203 u8 8) u20 20) 24),(R (R Z5398 u48 48) u90 90),(R u24 (R (R Z1203 u8 8) u20 20) 24),(R u24 (R (R Z1203 u8 8) u20 20) 24)⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨Z3351,(R Z6925 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5058 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1546 126),(R Z5525 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2551 121),Z6440,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,Z7148,Z3614,Z3614⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1768,(R Z5691 u48 48),Z1768,Z1768⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6702,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,⟨Z3866,Z7285,Z3866,Z3866⟩⟩,⟨⟨Z897,Z5254,Z897,Z897⟩,⟨(R Z1923 u69 69),(R (R Z5849 u48 48) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z3021 57),Z6812,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4251 u127 127),Z7562,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4933 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,(R Z5434 u107 107),Z1341,Z1341⟩,⟨(R (R Z2289 u106 106) u107 107),Z6260,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3390,(R Z6996 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1590,(R Z5576 u127 127),Z1590,Z1590⟩,⟨Z2610,(R Z6566 u28 28),Z2610,Z2610⟩,⟨Z3663,(R Z7173 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z684,(R (R (R Z5168 u20 20) u45 45) u84 84),Z684,Z684⟩,⟨Z1825,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1825,Z1825⟩,⟨(R u56 Z2828 56),Z6734,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z3971 u127 127),(R Z7398 u80 80),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩,⟨⟨Z943,(R Z5296 u48 48),Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z5972 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6850,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4375,(R Z7615 u99 99),Z4375,Z4375⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4962 u14 14),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1381,(R (R Z5457 u38 38) u48 48),Z1381,Z1381⟩,⟨Z2431,(R Z6334 u80 80),Z2431,Z2431⟩,⟨Z3488,Z7027,Z3488,Z3488⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z5097 u20 20) u84 84),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5617 u45 45) u107 107),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2648,Z6614,Z2648,Z2648⟩,⟨Z3763,Z7212,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1844,(R (R Z5790 u45 45) u107 107),Z1844,Z1844⟩,⟨(R Z2877 u127 127),(R Z6754 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R (R Z4134 u20 20) u84 84),(R Z7456 u80 80),(R (R Z4134 u20 20) u84 84),(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5329 u38 38) u90 90),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨(R u126 Z3199 126),Z6875,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4471 u38 38),(R (R Z7749 u28 28) u99 99),(R Z4471 u38 38),(R Z4471 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4650 u48 48),Z7787,(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6094,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z6899,Z3321,Z3321⟩⟩,⟨⟨Z292,(R Z5000 u14 14),Z292,Z292⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,⟨(R u57 Z2516 57),(R Z6412 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7092,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5123 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1741,(R Z5661 u38 38),Z1741,Z1741⟩,⟨Z2694,Z6670,Z2694,Z2694⟩,⟨Z3833,Z7269,Z3833,Z3833⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5231,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1899,(R (R Z5831 u45 45) u127 127),Z1899,Z1899⟩,⟨(R u121 Z2958 121),(R Z6789 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7485 u80 80),(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4915 u14 14) u20 20) u84 84),(R Z7827 u99 99),(R u1 Z39 1)⟩,⟨(R u57 Z1244 57),(R (R Z5407 u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,(R Z6194 u28 28),Z2209,Z2209⟩,⟨Z3357,(R (R Z6939 u80 80) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5062 u20 20) u38 38) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1557,(R Z5536 u38 38),Z1557,Z1557⟩,⟨(R (R Z2582 u54 54) u58 58),Z6448,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3620,(R Z7153 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z631,(R (R (R Z5143 u20 20) u38 38) u84 84),Z631,Z631⟩,⟨Z1787,Z5696,Z1787,Z1787⟩,⟨(R u85 Z2764 85),Z6714,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3881,Z7289,Z3881,Z3881⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5267 u38 38) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,Z5858,Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6816,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4269 u38 38) u90 90),(R (R Z7590 u28 28) u99 99),(R (R Z4269 u38 38) u90 90),(R (R Z4269 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4938 u14 14) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),Z5439,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z6276,Z2339,Z2339⟩,⟨Z3427,Z7003,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1602 u127 127),(R Z5589 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2619,(R Z6576 u99 99),Z2619,Z2619⟩,⟨Z3689,(R Z7188 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z5173 u20 20) u48 48) u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1829,(R (R Z5730 u38 38) u45 45),Z1829,Z1829⟩,⟨(R u56 Z2832 56),Z6740,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z4055 u14 14),(R Z7415 u80 80),(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5312 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z5980,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3115,Z6857,Z3115,Z3115⟩,⟨Z4399,Z7628,Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4968 u14 14) u38 38),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1387,(R (R Z5474 u48 48) u107 107),Z1387,Z1387⟩,⟨(R Z2451 u127 127),Z6350,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3500,Z7032,Z3500,Z3500⟩⟩,⟨⟨Z493,(R (R Z5103 u20 20) u84 84),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z5628 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z6628,Z2661,Z2661⟩,⟨Z3780,Z7222,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z745 71),(R Z5204 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1858,(R (R Z5796 u48 48) u107 107),Z1858,Z1858⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6759,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7465 u80 80),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5339 u90 90) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z2061,Z6020,Z2061,Z2061⟩,⟨(R u126 Z3204 126),Z6880,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4530 u38 38),(R (R Z7753 u28 28) u99 99),(R Z4530 u38 38),(R Z4530 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4691 u127 127),(R Z7798 u99 99),(R u65 Z23 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6118,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3326,Z6909,Z3326,Z3326⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z5006 u14 14) u38 38),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1487 85),(R Z5510 u38 38),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2535 121),(R Z6424 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7129 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1754,(R Z5674 u107 107),Z1754,Z1754⟩,⟨(R Z2713 u120 120),Z6682,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3854,(R Z7274 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z853 65),(R Z5239 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z5838 u48 48),Z1905,Z1905⟩,⟨(R u121 Z2962 121),(R Z6796 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4199,(R Z7525 u28 28),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4920 u14 14) u20 20) u84 84) u127 127),Z7835,(R u1 Z43 1)⟩,⟨(R u121 Z1277 121),(R Z5420 u38 38),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2244 42),Z6212,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3375,(R Z6943 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5067 u20 20) u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1568,(R (R Z5552 u48 48) u107 107),Z1568,Z1568⟩,⟨Z2589,(R (R Z6542 u28 28) u99 99),Z2589,Z2589⟩,⟨Z3644,(R Z7157 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z641,(R (R (R (R Z5157 u20 20) u45 45) u84 84) u107 107),Z641,Z641⟩,⟨Z1791,(R Z5701 u127 127),Z1791,Z1791⟩,⟨(R u126 Z2807 126),(R Z6721 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3886,(R Z7322 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z917,(R (R Z5284 u107 107) u127 127),Z917,Z917⟩,⟨Z1966,Z5956,Z1966,Z1966⟩,⟨(R u121 Z3046 121),(R Z6842 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4291 u90 90),(R Z7594 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4947 u14 14) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1369,(R Z5446 u45 45),Z1369,Z1369⟩,⟨(R Z2346 u110 110),(R Z6294 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,Z7014,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,(R Z5597 u127 127),Z1606,Z1606⟩,⟨Z2626,Z6588,Z2626,Z2626⟩,⟨Z3708,(R (R Z7195 u80 80) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z705,(R (R Z5178 u20 20) u84 84),Z705,Z705⟩,⟨Z1833,(R (R Z5736 u38 38) u48 48),Z1833,Z1833⟩,⟨Z2837,Z6744,Z2837,Z2837⟩,⟨(R Z4107 u14 14),(R (R Z7444 u28 28) u80 80),(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩,⟨⟨(R u85 Z1051 85),(R (R Z5318 u90 90) u107 107),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3120,Z6861,Z3120,Z3120⟩,⟨Z4423,(R Z7739 u28 28),Z4423,Z4423⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4978 u14 14) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1393,(R (R Z5481 u45 45) u48 48),Z1393,Z1393⟩,⟨Z2486,Z6368,Z2486,Z2486⟩,⟨Z3506,Z7045,Z3506,Z3506⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5109 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5636 u48 48),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2665 u99 99),(R Z6636 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3795,(R (R Z7250 u28 28) u99 99),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z751 71),Z5209,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1862,(R Z5803 u107 107),Z1862,Z1862⟩,⟨(R u57 Z2946 57),(R Z6764 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7469 u80 80) u99 99),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨(R u85 Z1108 85),(R Z5346 u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2074,Z6028,Z2074,Z2074⟩,⟨Z3231,Z6885,Z3231,Z3231⟩,⟨(R (R Z4594 u48 48) u107 107),(R Z7760 u28 28),(R (R Z4594 u48 48) u107 107),(R (R Z4594 u48 48) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4614 u107 107),(R Z7766 u28 28),(R u1 Z7 1)⟩,⟨Z1121,(R (R Z5354 u90 90) u107 107),Z1121,Z1121⟩,⟨(R Z2081 u120 120),Z6068,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),Z6892,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4990 u14 14) u127 127),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5488 u48 48),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6382,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3546,Z7066,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5115 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),(R Z5649 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2672 56),(R Z6646 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3809,Z7260,Z3809,Z3809⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),Z5218,(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨(R Z1868 u99 99),(R (R Z5816 u107 107) u127 127),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u121 Z2951 121),(R Z6780 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4167 u20 20) u84 84),(R Z7474 u80 80),(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4907 u14 14) u20 20) u84 84),Z7812,(R u65 Z32 65)⟩,⟨(R u56 (R u24 Z1186 24) 56),(R (R Z5395 u45 45) u90 90),(R u56 (R u24 Z1186 24) 56),(R u56 (R u24 Z1186 24) 56)⟩,⟨Z2194,Z6154,Z2194,Z2194⟩,⟨Z3337,Z6915,Z3337,Z3337⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5046 u14 14) u127 127),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u126 Z1536 126),Z5517,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2547 121),Z6434,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7143,Z3596,Z3596⟩⟩,⟨⟨Z599,(R (R Z5134 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1763 u106 106),(R Z5685 u45 45),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2719,Z6696,Z2719,Z2719⟩,⟨Z3862,Z7281,Z3862,Z3862⟩⟩,⟨⟨Z873,(R Z5250 u45 45),Z873,Z873⟩,⟨(R Z1920 u69 69),(R Z5845 u48 48),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3018,Z6809,Z3018,Z3018⟩,⟨(R Z4223 u45 45),(R Z7547 u99 99),(R Z4223 u45 45),(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4925 u14 14),Z7849,(R u65 Z64 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5427,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),Z6232,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R (R Z5073 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨Z1580,(R Z5566 u48 48),Z1580,Z1580⟩,⟨Z2605,(R Z6558 u28 28),Z2605,Z2605⟩,⟨Z3654,Z7166,Z3654,Z3654⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R (R Z5165 u20 20) u45 45) u48 48) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1822,(R (R Z5720 u38 38) u107 107),Z1822,Z1822⟩,⟨Z2825,Z6728,Z2825,Z2825⟩,⟨(R Z3939 u107 107),(R Z7378 u99 99),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5291 u45 45) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1976 u110 110),Z5966,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3079,(R Z6847 u28 28),Z3079,Z3079⟩,⟨(R Z4339 u45 45),Z7609,(R Z4339 u45 45),(R Z4339 u45 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4955 u14 14) u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1377,(R Z5453 u127 127),Z1377,Z1377⟩,⟨(R Z2426 u48 48),(R Z6326 u80 80),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3471,(R Z7021 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z436,(R (R (R Z5094 u20 20) u45 45) u84 84),Z436,Z436⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5603 u38 38),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2643,(R Z6602 u99 99),Z2643,Z2643⟩,⟨Z3754,(R Z7208 u99 99),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5185 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1838,(R (R Z5749 u38 38) u127 127),Z1838,Z1838⟩,⟨(R Z2874 u120 120),(R Z6749 u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7451 u28 28) u80 80),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨(R u85 Z1060 85),(R (R Z5326 u90 90) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u71 Z2019 71),Z6006,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6869,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4439 u45 45),(R Z7745 u28 28),(R Z4439 u45 45),(R Z4439 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4631 u45 45),(R Z7777 u99 99),(R u1 Z15 1)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5361 u90 90),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u57 Z2097 57),Z6080,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩,⟨⟨Z289,(R Z4996 u14 14),Z289,Z289⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),Z5495,(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7081 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u42 Z1726 42),(R (R Z5656 u38 38) u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2680,Z6656,Z2680,Z2680⟩,⟨Z3828,(R Z7265 u99 99),Z3828,Z3828⟩⟩,⟨⟨(R u1 Z825 1),(R Z5224 u38 38),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5821 u45 45) u48 48),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2955 121),(R (R Z6786 u80 80) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4175 u20 20) u84 84),(R Z7482 u80 80),(R (R Z4175 u20 20) u84 84),(R (R Z4175 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4912 u14 14) u20 20) u84 84) u107 107),(R Z7824 u99 99),(R u1 Z36 1)⟩,⟨Z1235,(R (R Z5399 u48 48) u90 90),Z1235,Z1235⟩,⟨Z2202,(R Z6176 u80 80),Z2202,Z2202⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5059 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨Z2560,Z6442,Z2560,Z2560⟩,⟨Z3615,Z7149,Z3615,Z3615⟩⟩,⟨⟨Z626,(R (R (R (R Z5140 u20 20) u38 38) u45 45) u84 84),Z626,Z626⟩,⟨Z1770,(R (R Z5692 u48 48) u127 127),Z1770,Z1770⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6708,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,⟨Z3868,Z7286,Z3868,Z3868⟩⟩,⟨⟨Z909,(R Z5257 u127 127),Z909,Z909⟩,⟨Z1951,(R (R Z5852 u48 48) u127 127),Z1951,Z1951⟩,⟨(R u57 Z3022 57),Z6813,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4255 u90 90),Z7566,(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4935 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,(R Z5435 u45 45),Z1355,Z1355⟩,⟨Z2332,Z6264,Z2332,Z2332⟩,⟨Z3422,(R Z6997 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1591,Z5577,Z1591,Z1591⟩,⟨Z2611,Z6570,Z2611,Z2611⟩,⟨Z3665,Z7180,Z3665,Z3665⟩⟩,⟨⟨Z686,(R (R (R Z5170 u20 20) u45 45) u84 84),Z686,Z686⟩,⟨Z1826,(R (R Z5726 u38 38) u45 45),Z1826,Z1826⟩,⟨(R u56 Z2829 56),Z6735,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R (R (R Z4049 u14 14) u20 20) u84 84),(R (R Z7404 u80 80) u99 99),(R (R (R Z4049 u14 14) u20 20) u84 84),(R (R (R Z4049 u14 14) u20 20) u84 84)⟩⟩,⟨⟨Z958,(R (R Z5297 u48 48) u127 127),Z958,Z958⟩,⟨(R u7 Z1986 7),Z5974,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6852,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R Z4379 u38 38),(R Z7616 u99 99),(R Z4379 u38 38),(R Z4379 u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4965 u14 14) u127 127),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1384,(R Z5459 u38 38),Z1384,Z1384⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6340 u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3489,Z7028,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5098 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5623 u107 107),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2652,Z6622,Z2652,Z2652⟩,⟨Z3775,(R Z7217 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1855,(R (R Z5792 u45 45) u107 107),Z1855,Z1855⟩,⟨(R u56 Z2884 56),Z6756,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R (R Z4135 u20 20) u84 84),(R (R Z7461 u80 80) u99 99),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5332 u45 45) u90 90),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u56 Z2036 56),Z6014,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3200 126),Z6876,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4483 u45 45),(R (R Z7750 u28 28) u99 99),(R Z4483 u45 45),(R Z4483 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4658 u48 48),Z7789,(R u65 Z19 65)⟩,⟨(R u7 Z1149 7),(R (R Z5368 u38 38) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6100,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨Z293,(R (R Z5001 u14 14) u127 127),Z293,Z293⟩,⟨(R u85 Z1481 85),(R Z5505 u127 127),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z7097 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5125 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1744,(R (R Z5662 u38 38) u127 127),Z1744,Z1744⟩,⟨Z2695,Z6672,Z2695,Z2695⟩,⟨Z3835,Z7271,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z847 65),Z5233,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R Z5833 u45 45),Z1900,Z1900⟩,⟨(R u121 Z2959 121),(R Z6790 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7491 u28 28),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4916 u14 14) u20 20) u84 84),(R Z7828 u99 99),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),(R Z5413 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6200,Z2210,Z2210⟩,⟨Z3359,(R Z6940 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1560,(R Z5537 u38 38),Z1560,Z1560⟩,⟨(R Z2584 u58 58),(R Z6534 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3632,(R Z7154 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z632,(R (R (R Z5144 u20 20) u38 38) u84 84),Z632,Z632⟩,⟨Z1788,(R Z5697 u127 127),Z1788,Z1788⟩,⟨Z2766,Z6715,Z2766,Z2766⟩,⟨Z3882,Z7290,Z3882,Z3882⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5277 u45 45) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,(R Z5859 u127 127),Z1960,Z1960⟩,⟨(R u57 Z3032 57),(R Z6839 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4271 u38 38) u90 90),(R Z7591 u28 28),(R (R Z4271 u38 38) u90 90),(R (R Z4271 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4939 u14 14) u90 90),Z87,Z87⟩,⟨(R Z1364 u28 28),(R Z5442 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u110 110),Z6284,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3428,Z7005,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u127 127),(R Z5590 u45 45),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2620,Z6580,Z2620,Z2620⟩,⟨Z3690,(R Z7189 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5174 u20 20) u48 48) u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1830,(R (R (R Z5731 u38 38) u45 45) u127 127),Z1830,Z1830⟩,⟨(R u56 Z2833 56),(R Z6741 u99 99),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R Z4067 u14 14),(R (R Z7416 u80 80) u99 99),(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩,⟨⟨(R Z967 u84 84),(R Z5314 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3117,Z6858,Z3117,Z3117⟩,⟨Z4407,Z7629,Z4407,Z4407⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4971 u14 14) u45 45),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1389,(R Z5475 u107 107),Z1389,Z1389⟩,⟨(R (R Z2452 u107 107) u127 127),Z6352,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3501,(R Z7038 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5104 u20 20) u38 38) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1669 1),(R Z5630 u45 45),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2662 u99 99),(R Z6630 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3783,Z7223,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z746 71),(R Z5206 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1859,(R (R Z5798 u48 48) u107 107),Z1859,Z1859⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6760,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨(R (R (R Z4145 u20 20) u38 38) u84 84),(R Z7466 u80 80),(R (R (R Z4145 u20 20) u38 38) u84 84),(R (R (R Z4145 u20 20) u38 38) u84 84)⟩⟩,⟨⟨Z1076,(R Z5340 u90 90),Z1076,Z1076⟩,⟨Z2067,Z6022,Z2067,Z2067⟩,⟨(R u126 Z3206 126),Z6881,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4531 u38 38),(R Z7754 u28 28),(R Z4531 u38 38),(R Z4531 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4702,(R Z7799 u99 99),(R u65 Z25 65)⟩,⟨(R u71 Z1172 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6136,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3327,Z6911,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5008 u14 14) u38 38),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u85 Z1490 85),(R Z5512 u107 107),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u121 Z2538 121),Z6426,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,(R (R Z7130 u28 28) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5130 u20 20) u45 45) u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1757,(R Z5676 u107 107),Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),Z6686,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3858,(R Z7275 u99 99),Z3858,Z3858⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5243,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1908,(R Z5839 u48 48),Z1908,Z1908⟩,⟨(R u121 Z2963 121),(R Z6799 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4203,(R Z7526 u28 28),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4921 u14 14) u90 90),Z7843,(R u1 Z44 1)⟩,⟨(R u121 Z1279 121),(R Z5422 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2245 42),Z6218,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3376,(R Z6945 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5068 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1569,(R Z5557 u107 107),Z1569,Z1569⟩,⟨Z2590,(R (R Z6544 u28 28) u99 99),Z2590,Z2590⟩,⟨Z3645,Z7160,Z3645,Z3645⟩⟩,⟨⟨Z644,(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),Z644,Z644⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨(R u126 Z2815 126),Z6723,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7354 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨Z928,(R (R Z5285 u45 45) u48 48),Z928,Z928⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R u121 Z3048 121),(R Z6843 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4311 u90 90) u127 127),(R Z7595 u28 28),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4951 u14 14) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1372,(R Z5447 u48 48),Z1372,Z1372⟩,⟨Z2401,(R Z6300 u80 80),Z2401,Z2401⟩,⟨Z3445,Z7015,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5088 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u24 Z1614 24),(R (R Z5599 u38 38) u107 107),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2632,Z6592,Z2632,Z2632⟩,⟨Z3713,(R Z7197 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5179 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1834,Z1834⟩,⟨Z2863,Z6745,Z2863,Z2863⟩,⟨(R (R Z4119 u14 14) u127 127),(R (R Z7445 u28 28) u80 80),(R (R Z4119 u14 14) u127 127),(R (R Z4119 u14 14) u127 127)⟩⟩,⟨⟨(R u85 Z1053 85),(R (R Z5319 u45 45) u90 90),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u71 Z2007 71),Z5998,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3121,(R Z6864 u99 99),Z3121,Z3121⟩,⟨(R Z4427 u38 38),(R Z7740 u28 28),(R Z4427 u38 38),(R Z4427 u38 38)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4979 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z1426 76),(R Z5482 u45 45),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2488,Z6370,Z2488,Z2488⟩,⟨Z3528,(R Z7046 u99 99),Z3528,Z3528⟩⟩,⟨⟨Z519,(R (R Z5110 u20 20) u84 84),Z519,Z519⟩,⟨(R u65 Z1692 65),(R (R Z5637 u48 48) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z6638 u99 99),Z2666,Z2666⟩,⟨Z3801,(R Z7252 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z754 u80 80),Z5210,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1863,(R (R Z5806 u107 107) u127 127),Z1863,Z1863⟩,⟨(R u57 Z2947 57),(R Z6769 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4158 u20 20) u45 45) u84 84),(R (R Z7470 u80 80) u99 99),(R (R (R Z4158 u20 20) u45 45) u84 84),(R (R (R Z4158 u20 20) u45 45) u84 84)⟩⟩,⟨⟨(R u85 Z1109 85),(R Z5348 u90 90),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z2077 u120 120),Z6030,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6886 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R (R Z4595 u48 48) u107 107),(R Z7761 u28 28),(R (R Z4595 u48 48) u107 107),(R (R Z4595 u48 48) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32830 ok32830)
