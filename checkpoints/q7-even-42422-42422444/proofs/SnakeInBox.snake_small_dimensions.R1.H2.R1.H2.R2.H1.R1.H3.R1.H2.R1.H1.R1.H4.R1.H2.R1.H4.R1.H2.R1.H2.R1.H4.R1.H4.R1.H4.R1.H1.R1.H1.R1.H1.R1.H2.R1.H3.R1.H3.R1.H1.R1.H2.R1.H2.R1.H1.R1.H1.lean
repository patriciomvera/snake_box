import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117018059967332363) (lf 155653) (lf 155653)) (node (lf 96218878664867) (lf 1026937269984591924) (lf 96218878664867) (lf 96218878664867)) (node (lf 51133264076821) (lf 1026943867457142880) (lf 51133264076821) (lf 51133264076821)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 352267) (lf 7822320290746845429784) (lf 352267) (lf 352267)) (node (lf 3959840803) (lf 8412697182392592056374) (lf 3959840803) (lf 3959840803)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 7305793443383040573466) (lf 3277119) (lf 3277119))) (node (node (lf 5704687637) (lf 7114063912) (lf 5704687637) (lf 5704687637)) (node (lf 14161600707) (lf 136347495776314) (lf 14161600707) (lf 14161600707)) (node (lf 59930565173291) (lf 1130525563267301412) (lf 59930565173291) (lf 59930565173291)) (lf 3416479)) (node (node (lf 794649) (lf 8412670155297269645356) (lf 794649) (lf 794649)) (node (lf 981897982156300426) (lf 1026930673317609544) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 16443293766) (lf 2040053) (lf 2040053)) (lf 125351036928011))) (node (node (node (lf 1597575) (lf 1116976278524985368) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 1117018059967332404) (lf 103915460059277) (lf 103915460059277)) (node (lf 14899888326) (lf 137998105485324) (lf 14899888326) (lf 14899888326)) (node (lf 3260687) (lf 101165002047508) (lf 3260687) (lf 3260687))) (node (node (lf 139271) (lf 954846691000483864) (lf 139271) (lf 139271)) (node (lf 101717107957927) (lf 1116992771602710582) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321753) (lf 137999044263958) (lf 6510321753) (lf 6510321753)) (node (lf 3457357) (lf 12349423658) (lf 3457357) (lf 3457357))) (node (node (lf 48929945346069) (lf 1117012562409111592) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377215173) (lf 1117004865827602496) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941733) (lf 1130500274902138922) (lf 1941733) (lf 1941733)) (lf 918817895927611416)) (node (node (lf 11476983971) (lf 94566456573996) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 9150566957436944203852) (lf 121509793800333) (lf 121509793800333)) (node (lf 2039929) (lf 16443621486) (lf 2039929) (lf 2039929)) (lf 123154362794048))) (node (node (node (lf 4630814725) (lf 83569997676568) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 900819985864589366) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1130496974085505032) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 891813891221798932) (lf 3227941) (lf 3227941))) (node (node (lf 1695903) (lf 1008900880973791272) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909034) (lf 109958276907066) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 2056214) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 6107127827) (lf 1008900880973856812) (lf 6107127827) (lf 6107127827)) (node (lf 12027736546106338197510) (lf 123152416636992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941681) (lf 1130514568956166192) (lf 1941681) (lf 1941681)) (lf 94565113888779)) (node (node (lf 125905692565637) (lf 125351036928052) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 8265123246295321624660) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 74772696449032) (lf 893021) (lf 893021)) (lf 109960223506504))) (node (node (node (lf 1122439) (lf 954846689523875864) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715651750) (lf 9150485880549023481910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1810525) (lf 1130494775330652172) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 13288128534) (lf 3391797) (lf 3391797))) (node (node (lf 1543675923) (lf 1026920777309929512) (lf 1543675923) (lf 1543675923)) (node (lf 105015575691422) (lf 1008926169741606970) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808136231) (lf 1130525562596212762) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 1302559) (lf 1008900880973955116) (lf 1302559) (lf 1302559)) (node (lf 110514207752328) (lf 918844283602698312) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007219) (lf 134702925807678) (lf 2007219) (lf 2007219)) (lf 9329164340)) (node (node (lf 819750800901554310) (lf 954873077803057204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 116556689129556) (lf 1728595) (lf 1728595)) (node (lf 69826975227967) (lf 108860778528776) (lf 69826975227967) (lf 69826975227967)) (lf 116556688949259)))) (node (node (node (node (lf 286731) (lf 126453166358630) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 1008926169741606964) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 9150621011627589025888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3383707) (lf 747674509863337996) (lf 3383707) (lf 3383707))) (node (node (lf 1400971) (lf 9150485864056349065240) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703204) (lf 981884782781349942) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364451359) (lf 101165002874900) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440961) (lf 1071941381092212762) (lf 3440961) (lf 3440961))) (node (node (lf 116558434312338) (lf 109959619084328) (lf 116558434312338) (lf 116558434312338)) (node (lf 46734412161093) (lf 954873077803057216) (lf 46734412161093) (lf 46734412161093)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 4362280977) (lf 981879283881033772) (lf 4362280977) (lf 4362280977)) (node (lf 42336231399437) (lf 1117002666804592712) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 138002265997386) (lf 8523817079) (lf 8523817079)) (lf 9329000506))) (node (node (node (lf 1335443) (lf 7527046284777389129752) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8456585268) (lf 103915460010125) (lf 103915460010125)) (node (lf 135254830104774) (lf 138000521404464) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227927) (lf 7010456383720266088468) (lf 3227927) (lf 3227927))) (node (node (lf 1187979) (lf 9150566928849641881624) (lf 1187979) (lf 1187979)) (node (lf 1107989974287311026) (lf 119852807749690) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 140752589668572) (lf 138000118136854) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391829) (lf 108863462883376) (lf 3391829) (lf 3391829))) (node (node (lf 1677893641) (lf 1117015860944044072) (lf 1677893641) (lf 1677893641)) (node (lf 117111747289221) (lf 1026937269984591936) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 1130512369530224682) (lf 15906676909) (lf 15906676909)) (lf 1035911486239457304)) (node (node (lf 15235113123) (lf 954863182198259764) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 1008918473831350348) (lf 6375989323) (lf 6375989323)) (node (lf 206716307144792) (lf 5682227753418909384712) (lf 206716307144792) (lf 206716307144792)) (lf 126452897726528))) (node (node (node (lf 13221568645) (lf 819738699360550936) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 1008906378532094006) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 1130507969201946632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 882786896731209748) (lf 3309863) (lf 3309863))) (node (node (lf 1140957193) (lf 3892740136) (lf 1140957193) (lf 1140957193)) (node (lf 1548460) (lf 981896874993221690) (lf 1548460) (lf 1548460)) (node (lf 13134604253569890156580) (lf 1130496975293464602) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391845) (lf 999907975236354118) (lf 3391845) (lf 3391845))) (node (node (lf 86871821664394) (lf 94566456131628) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503843527) (lf 1117018059967332416) (lf 15503843527) (lf 15503843527)) (node (lf 974947) (lf 16845766704) (lf 974947) (lf 974947)) (lf 9060220980)) (node (node (lf 125355399856260) (lf 8456192052) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695949) (lf 8412724220483030745172) (lf 1695949) (lf 1695949)) (node (lf 2056413) (lf 84671522357256) (lf 2056413) (lf 2056413)) (lf 954875280517398604))) (node (node (node (lf 79790579942186610048679940) (lf 83569997725720) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215841098488869093392) (lf 8265060179407863906358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 761947) (lf 1130507969470382092) (lf 761947) (lf 761947)) (node (lf 3522869) (lf 828753601236353050) (lf 3522869) (lf 3522869))) (node (node (lf 5570256915) (lf 109955995090984) (lf 5570256915) (lf 5570256915)) (node (lf 1597507) (lf 1117012562409111610) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 1130494776941264932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3252619)) (node (node (lf 778271) (lf 7527172396562072010796) (lf 778271) (lf 778271)) (node (lf 50032947060803) (lf 9150539933640156676168) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 16845881406) (lf 2023603) (lf 2023603)) (lf 918834388602028086)) (node (node (lf 8486322024707295297670) (lf 1117002666804314164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470404363979179180050) (lf 1008926170412744794) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 14093884496544902529086) (lf 130851011411976) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1035947770391609434)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329164394) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1117012562409111604) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364932) (lf 1117015861346893920) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260681) (lf 882806691430170636) (lf 3260681) (lf 3260681))) (node (node (lf 5167751181) (lf 8265060162915189489688) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (node (lf 15101321423) (lf 1130512368053829652) (lf 15101321423) (lf 15101321423)) (node (lf 3178821) (lf 11006574628) (lf 3178821) (lf 3178821))) (node (node (lf 84022336846697872777953286) (lf 112157300195368) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97926681079912863791333380) (lf 109958276907072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176132714901618730) (lf 1130511269750145062) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441023)) (node (node (lf 2885984291) (lf 9150593961442522431532) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939107644646129676) (lf 8412670172889455689804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800631) (lf 1130534361910591562) (lf 8523800631) (lf 8523800631)) (lf 109960223064128))) (node (node (node (lf 1089541) (lf 83567179104280) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 954863182198292534) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426865737) (lf 138004682154094) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 828753600833699860) (lf 3244315) (lf 3244315))) (node (node (lf 1695889) (lf 1008889887871205400) (lf 1695889) (lf 1695889)) (node (lf 136901614297241) (lf 7114063930) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181492323) (lf 138001460477974) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 12752191550) (lf 3539285) (lf 3539285))) (node (node (lf 101165338624136) (lf 1117019159478976552) (lf 101165338624136) (lf 101165338624136)) (node (lf 8412634141899923931268) (lf 116556688949312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076833871) (lf 1130525563669954602) (lf 61030076833871) (lf 61030076833871)) (lf 109960223064104)) (node (node (lf 55528894275619) (lf 1035927976698888244) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 140754200461496) (lf 828743704423596040) (lf 140754200461496) (lf 140754200461496)) (lf 136347495432203))) (node (node (node (lf 11074183301) (lf 8043600154838469885976) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 1116992771199598646) (lf 12819243183) (lf 12819243183)) (node (lf 104576584816600607743361050) (lf 1130525561388253192) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391789) (lf 1071938082557329428) (lf 3391789) (lf 3391789))) (node (node (lf 401425) (lf 119852807651368) (lf 401425) (lf 401425)) (node (lf 69823350956087) (lf 1117004865827602490) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 1130507970409906202) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539301) (lf 130855440597066) (lf 3539301) (lf 3539301))) (node (node (lf 221205) (lf 94562295431212) (lf 221205) (lf 221205)) (node (lf 40136939708425) (lf 8456585280) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007667) (lf 16443179096) (lf 1007667) (lf 1007667)) (lf 116557292929076)) (node (node (lf 56628540153895) (lf 119852807749684) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679561) (lf 1008922873220038740) (lf 1679561) (lf 1679561)) (node (lf 2105533) (lf 96766150443016) (lf 2105533) (lf 2105533)) (lf 112159515033676))) (node (node (node (lf 110511187370117) (lf 918817891968090136) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686289) (lf 8043735279319965663286) (lf 11879686289) (lf 11879686289)) (node (lf 6241820749) (lf 1130514566540247052) (lf 6241820749) (lf 6241820749)) (node (lf 3522871) (lf 765696604954247194) (lf 3522871) (lf 3522871))) (node (node (lf 12013756563) (lf 7114014760) (lf 12013756563) (lf 12013756563)) (node (lf 5033746499) (lf 123152416636986) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 134702523777060) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 4228112407) (lf 9150485875051465343020) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 9150566955237920948296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 1103503967650562116) (lf 1859795) (lf 1859795)) (lf 4295442439)) (node (node (lf 26940786647049) (lf 1008918473160097844) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 666609716570521612) (lf 17249018081) (lf 17249018081)) (lf 119856096591962)))) (node (node (node (node (lf 1335429) (lf 83566373699608) (lf 1335429) (lf 1335429)) (node (lf 103915728511147) (lf 123152416636980) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098999269653250196) (lf 1117018060370149476) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244301) (lf 108861046964236) (lf 3244301) (lf 3244301))) (node (node (lf 918813498284261508) (lf 8043735262827291246616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65425170161687) (lf 1035927976967716918) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008928926708908190) (lf 1130525562193559572) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 108862791794726) (lf 3293511) (lf 3293511))) (node (node (lf 10256632915856606773254) (lf 1117009263874179112) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840311491) (lf 981896874993221696) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315742765) (lf 1130525563401519142) (lf 7315742765) (lf 7315742765)) (lf 83571943833624)) (node (node (lf 11208532131) (lf 1026915281496997932) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 954875279644983372) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 138004682096728) (lf 16712130743) (lf 16712130743)) (lf 116557292929088))) (node (node (node (lf 4630585349) (lf 981868287690702872) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 1035927976698921014) (lf 3288719403) (lf 3288719403)) (node (lf 53332287234073) (lf 137997836271624) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 828759098391920660) (lf 3522845) (lf 3522845))) (node (node (lf 1302663) (lf 83571340296216) (lf 1302663) (lf 1302663)) (node (lf 136351858475160) (lf 954873077803057210) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789603) (lf 16442392598) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 15973417070) (lf 3440987) (lf 3440987))) (node (node (lf 12349284488) (lf 819749693805723692) (lf 12349284488) (lf 12349284488)) (node (lf 56629748359235) (lf 1117012562409111616) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911023) (lf 138001058758704) (lf 16040911023) (lf 16040911023)) (lf 136348770959400)) (node (node (lf 55528894308389) (lf 109955995090996) (lf 55528894308389) (lf 55528894308389)) (node (lf 1958095) (lf 1035940072937799756) (lf 1958095) (lf 1958095)) (node (lf 1007707) (lf 693629111150755848) (lf 1007707) (lf 1007707)) (lf 1026930675263766600))) (node (node (node (lf 73735) (lf 819738703521300504) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 8043681236124437119030) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 1130484879725854732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211569) (lf 104465953177622) (lf 3211569) (lf 3211569))) (node (node (lf 11879456905) (lf 136347495333928) (lf 11879456905) (lf 11879456905)) (node (lf 96114251527134608588390430) (lf 1026937269984591930) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099008066820014244) (lf 1130514567479771162) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457387)) (node (node (lf 172045) (lf 94565114003500) (lf 172045) (lf 172045)) (node (lf 13490512069) (lf 8265060189303468556360) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 1103489673596534846) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154631229492)) (node (node (lf 88859811120685952419553286) (lf 7114063924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1843401) (lf 1035944469642133588) (lf 1843401) (lf 1843401)) (node (lf 1941725) (lf 104462731952136) (lf 1941725) (lf 1941725)) (lf 116557293109332))) (node (node (node (lf 900803497552822404) (lf 1026904284635594776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3959857203) (lf 954863183674900534) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 16845471756) (lf 14832853205) (lf 14832853205)) (node (lf 3473723) (lf 882806692369694746) (lf 3473723) (lf 3473723))) (node (node (lf 3556941843) (lf 116553870213160) (lf 3556941843) (lf 3556941843)) (node (lf 13624713411) (lf 1117018059967332410) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 1130512369127571492) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 14966841503) (lf 8412634126500250615852) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 1008916274808094792) (lf 120410416455883) (lf 120410416455883)) (node (lf 991349) (lf 1103512763743715396) (lf 991349) (lf 991349)) (lf 112159514787898)) (node (node (lf 90067113590792198824411146) (lf 1117004865827602484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 1035947769519194202) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 6051225687487578062860) (lf 3219847) (lf 3219847)) (lf 1117015862219309152))))) (node (node (node (node (node (lf 286725) (lf 125352782102539) (lf 286725) (lf 286725)) (node (lf 95669055742090) (lf 116555346772020) (lf 95669055742090) (lf 95669055742090)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 693631314334793740) (lf 3326211) (lf 3326211))) (node (node (lf 614411) (lf 8265042148516679974936) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 8486484158687564480566) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7453376403172240179226) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235091) (lf 136347495432232) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235342531) (lf 8456585274) (lf 15235342531) (lf 15235342531)) (node (lf 59930564976683) (lf 16443015204) (lf 59930564976683) (lf 59930564976683)) (lf 3441021)) (node (node (lf 532497) (lf 954857686116761644) (lf 532497) (lf 532497)) (node (lf 981896882577490058) (lf 9150611991234194735176) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 16845946950) (lf 2007269) (lf 2007269)) (lf 126450682773515))) (node (node (node (lf 1204363) (lf 774702702281457688) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 125352782102580) (lf 103915728511141) (lf 103915728511141)) (node (lf 16510599378) (lf 137999716098084) (lf 16510599378) (lf 16510599378)) (node (lf 3293455) (lf 81369766215700) (lf 3293455) (lf 3293455))) (node (node (lf 647199) (lf 9150539907251877609496) (lf 647199) (lf 647199)) (node (lf 105015777091751) (lf 109955995140154) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348696) (lf 134701180551190) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490125) (lf 111062083518506) (lf 3490125) (lf 3490125))) (node (node (lf 1677910025) (lf 119855223881768) (lf 1677910025) (lf 1677910025)) (node (lf 117111478853765) (lf 112158642372672) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941709) (lf 138001058709546) (lf 1941709) (lf 1941709)) (lf 954846692946640920)) (node (node (lf 12013854883) (lf 100059853537332) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 981896877409255500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583256) (lf 16846274670) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 123154631229504))) (node (node (node (lf 9463472261) (lf 1116976278525083672) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 918834384642506806) (lf 4228243499) (lf 4228243499)) (node (lf 52233044189259) (lf 1130500272620437512) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162407) (lf 909828289731313684) (lf 3162407) (lf 3162407))) (node (node (lf 1695919) (lf 1116987273641295912) (lf 1695919) (lf 1695919)) (node (lf 11585104751532957909018) (lf 1117002666804314170) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162274341) (lf 138004682096662) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408225) (lf 999906875724726340) (lf 3408225) (lf 3408225))) (node (node (lf 6107389979) (lf 1026915279751774252) (lf 6107389979) (lf 6107389979)) (node (lf 13490512067) (lf 1117015860944044096) (lf 13490512067) (lf 13490512067)) (node (lf 2105521) (lf 138000521166896) (lf 2105521) (lf 2105521)) (lf 94567328989228)) (node (node (lf 94569074278532) (lf 126450682773556) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 8412697198885266473044) (lf 16040714439) (lf 16040714439)) (node (lf 1711434936395595868) (lf 9126985736) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 109959619084299))) (node (node (node (lf 1368199) (lf 981868287690752024) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 900819989488533558) (lf 1450033) (lf 1450033)) (node (lf 6510321755) (lf 1130496974353940492) (lf 6510321755) (lf 6510321755)) (node (lf 3424565) (lf 720918) (lf 3424565) (lf 3424565))) (node (node (lf 1812111379) (lf 100062672109608) (lf 1812111379) (lf 1812111379)) (node (lf 105015575691422) (lf 1026940568519524410) (lf 105015575691422) (lf 105015575691422)) (node (lf 65427854647335) (lf 16442933274) (lf 65427854647335) (lf 65427854647335)) (lf 3359091)) (node (node (lf 253979) (lf 1026915279751872556) (lf 253979) (lf 253979)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 138001460691006) (lf 2056439) (lf 2056439)) (lf 100059450884103)) (node (node (lf 1035923583015338118) (lf 1008916274136809524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 1117009264277127252) (lf 6107603027) (lf 6107603027)) (node (lf 69826975096895) (lf 909801897425715208) (lf 69826975096895) (lf 69826975096895)) (lf 116557561708628)))) (node (node (node (node (lf 286739) (lf 136347495776267) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1026940568519524404) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 1035951068054077536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178761) (lf 765688908372852748) (lf 3178761) (lf 3178761))) (node (node (lf 1663115) (lf 900803496814116888) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703188) (lf 8412724203990356328502) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 105785658228184424664121374) (lf 138001058529300) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522881) (lf 7305703376888051138596) (lf 3522881) (lf 3522881))) (node (node (lf 954846693886673028) (lf 954875276826345512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 55530505183301) (lf 981894675969933376) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261609034) (lf 1130496976098770982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359103)) (node (node (lf 10625756967207314849808) (lf 981879285223211052) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 59928551710733) (lf 109959619362888) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 1130525565817438282) (lf 8121147495) (lf 8121147495)) (lf 136347495383051))) (node (node (node (lf 1597587) (lf 7822194189957278826520) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 136347898544180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287332425) (lf 138001460928574) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 693635712381304852) (lf 3277079) (lf 3277079))) (node (node (lf 1187975) (lf 981868290106933272) (lf 1187975) (lf 1187975)) (node (lf 1107986675685277862) (lf 123151745286202) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1859683) (lf 138000520839190) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 11811881008) (lf 3424597) (lf 3424597))) (node (node (lf 5972893717) (lf 125351439925288) (lf 5972893717) (lf 5972893717)) (node (lf 125907840311429) (lf 1035944469373550656) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 1130514568553513002) (lf 15906480301) (lf 15906480301)) (lf 1116976279532273688)) (node (node (lf 1351717) (lf 981884780365135924) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 9150593979034708475980) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477940) (lf 630578720528236552) (lf 140754200477940) (lf 140754200477940)) (lf 9060565056))) (node (node (node (lf 10000375941) (lf 7379517368183718068248) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1026920777310011446) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961290) (lf 1130512367248523272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195179) (lf 108861583835156) (lf 3195179) (lf 3195179))) (node (node (lf 139277) (lf 4295393320) (lf 139277) (lf 139277)) (node (lf 1564735) (lf 1008918473160097850) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1130500273828397082) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424613) (lf 13288276038) (lf 3424613) (lf 3424613))) (node (node (lf 119857371897994) (lf 7527091331768779194412) (lf 119857371897994) (lf 119857371897994)) (node (lf 8486430125394151096454) (lf 125352782102592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 1130534360165761072) (lf 974931) (lf 974931)) (lf 4295393291)) (node (node (lf 1026915284114751620) (lf 109955995140148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695945) (lf 8486511196778003169364) (lf 1695945) (lf 1695945)) (node (lf 2056381) (lf 738665111585325064) (lf 2056381) (lf 2056381)) (lf 981896878281670732))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278525132824) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215908654132681342992) (lf 8412634131997808754742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321749) (lf 1103489670241091596) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 7305658335394219212826) (lf 3359031) (lf 3359031))) (node (node (lf 10403094675) (lf 119852807700520) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 119855223881786) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 1103475378200330276) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 2080595991) (lf 7822320301741961707564) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 954873080621727816) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 1130534361105285182) (lf 2056419) (lf 2056419)) (lf 918834388870463542)) (node (node (lf 26940786663461) (lf 109959619084340) (lf 26940786663461) (lf 26940786663461)) (node (lf 1745107) (lf 9150593986731289870426) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902398014) (lf 6272559594774731063308) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 119853881704459)))) (node (node (node (node (lf 1106053) (lf 136348502573176) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 119855223881780) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269653364884) (lf 1035953267077333092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293449) (lf 101164465717260) (lf 3293449) (lf 3293449))) (node (node (lf 81000834017446539126980612) (lf 8412634115505134338072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 1008906380545622070) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321375) (lf 1130514567077117972) (lf 15101321375) (lf 15101321375)) (node (lf 3211591) (lf 96768163708966) (lf 3211591) (lf 3211591))) (node (node (lf 10256524826167014998022) (lf 1117004865827602472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111478853827) (lf 1117002666804314176) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 2886000675) (lf 1008900882987483180) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285601103884) (lf 8486457149184428113996) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986798647) (lf 2007128) (lf 7986798647) (lf 7986798647)) (lf 109960491499584))) (node (node (node (lf 872488965) (lf 900803493190074392) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 981884780365168694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972287513) (lf 1103458883646619656) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375389) (lf 747678907909849108) (lf 3375389) (lf 3375389))) (node (node (lf 1302667) (lf 9150611964845915668504) (lf 1302667) (lf 1302667)) (node (lf 12416630936) (lf 136347495432250) (lf 12416630936) (lf 12416630936)) (node (lf 6913024067) (lf 134703328296982) (lf 6913024067) (lf 6913024067)) (node (lf 3211609) (lf 13289062470) (lf 3211609) (lf 3211609))) (node (node (lf 10268868744) (lf 136347495776296) (lf 10268868744) (lf 10268868744)) (node (lf 8412670170696942895236) (lf 1008926169741606976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324303) (lf 16443064362) (lf 69826438324303) (lf 69826438324303)) (lf 7113867271)) (node (node (lf 29140078370853) (lf 1116992771199516724) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695947) (lf 1026932873683042380) (lf 1695947) (lf 1695947)) (node (lf 2056315) (lf 7231790284410349322248) (lf 2056315) (lf 2056315)) (lf 136348770959424))) (node (node (node (lf 13221666949) (lf 8264961083723387158552) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 100064014368822) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825607806998102042) (lf 16442785800) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 891797393312530454) (lf 3457325) (lf 3457325))) (node (node (lf 9731940489) (lf 123151745187880) (lf 9731940489) (lf 9731940489)) (node (lf 34638576148527) (lf 112158642372666) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820260004) (lf 1103489671180615706) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457383) (lf 14898937944) (lf 3457383) (lf 3457383))) (node (node (lf 221197) (lf 918828887084318764) (lf 221197) (lf 221197)) (node (lf 48933166964745) (lf 136347898544192) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 138003608961118) (lf 811091) (lf 811091)) (lf 123151745187847)) (node (node (lf 88858040197222780681601030) (lf 123151745286196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1843405) (lf 1026937270387376212) (lf 1843405) (lf 1843405)) (node (lf 2007277) (lf 855785093397463048) (lf 2007277) (lf 2007277)) (lf 112159515197516))) (node (node (node (lf 684626317392527492) (lf 954846689523925016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318457409680) (lf 8265096208204882935862) (lf 97318457409680) (lf 97318457409680)) (node (lf 761941) (lf 134699570364428) (lf 761941) (lf 761941)) (node (lf 3359035) (lf 792718202718519322) (lf 3359035) (lf 3359035))) (node (node (lf 14161240211) (lf 136347495383080) (lf 14161240211) (lf 14161240211)) (node (lf 5570617411) (lf 1117015860944044090) (lf 5570617411) (lf 5570617411)) (node (lf 135805189808295) (lf 1130507971080994852) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 6375858207) (lf 900814491930394668) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 981894678385999944) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 1130525565414785092) (lf 1859763) (lf 1859763)) (lf 9060220986)) (node (node (lf 1400875) (lf 1026932871938015284) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 1026940570264436826) (lf 1794259) (lf 1794259)) (node (lf 2105569) (lf 81373255860236) (lf 2105569) (lf 2105569)) (lf 123152416636939)))) (node (node (node (node (lf 1597573) (lf 918817891967893528) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1117015860944044084) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967005383) (lf 1117019159479009382) (lf 14967005383) (lf 14967005383)) (node (lf 3162383) (lf 909804096448970764) (lf 3162383) (lf 3162383))) (node (node (lf 7527046280383705464964) (lf 8265096191712208519192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 9150620988537844842550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 16442884116) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 111061815083046) (lf 3457353) (lf 3457353))) (node (node (lf 1253401) (lf 116556688949288) (lf 1253401) (lf 1253401)) (node (lf 125908377182403) (lf 1008918473160097856) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693645) (lf 16443031590) (lf 7315693645) (lf 7315693645)) (lf 83572212269080)) (node (node (lf 11476967587) (lf 9150620983040286703660) (lf 11476967587) (lf 11476967587)) (node (lf 14832738501) (lf 8265123241897275113548) (lf 14832738501) (lf 14832738501)) (node (lf 2023655) (lf 16443490398) (lf 2023655) (lf 2023655)) (lf 116553870213131))) (node (node (node (lf 2483134469) (lf 1008889885857579032) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 100062672142390) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769369) (lf 1130488177992351752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178785) (lf 792714904183635988) (lf 3178785) (lf 3178785))) (node (node (lf 1433735) (lf 1116976278928293912) (lf 1433735) (lf 1433735)) (node (lf 16644513944) (lf 981894675969933370) (lf 16644513944) (lf 16644513944)) (node (lf 15504007363) (lf 16845045782) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 108864402407486) (lf 3490139) (lf 3490139))) (node (node (lf 101165338624136) (lf 94562295382060) (lf 101165338624136) (lf 101165338624136)) (node (lf 12027628456416746422278) (lf 119855223881792) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407076245678) (lf 1130507971886301232) (lf 131407076245678) (lf 131407076245678)) (lf 819749699241558060)) (node (node (lf 55528894341157) (lf 116553870164020) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 1117004865827848268) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 101164196741128) (lf 1007675) (lf 1007675)) (lf 1035937874518523976))) (node (node (node (lf 188423) (lf 83567179153432) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 8265042165009354391606) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029609626) (lf 137998104707084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244337) (lf 12348751894) (lf 3244337) (lf 3244337))) (node (node (lf 1187977) (lf 8456142888) (lf 1187977) (lf 1187977)) (node (lf 12819284142) (lf 116555346772026) (lf 12819284142) (lf 12819284142)) (node (lf 1892455) (lf 84670247796762) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 761877) (lf 918828887084367916) (lf 761877) (lf 761877)) (node (lf 110514274869385) (lf 8412634141893413404744) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 1130511271360757822) (lf 2023669) (lf 2023669)) (lf 126450682724363)) (node (node (lf 88859811120685952352403462) (lf 136347495432244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646737) (lf 9150621005030519259220) (lf 1646737) (lf 1646737)) (node (lf 1941693) (lf 882780299661443080) (lf 1941693) (lf 1941693)) (lf 116555346771979))) (node (node (node (lf 1138699) (lf 83569997774872) (lf 1138699) (lf 1138699)) (node (lf 3557187619) (lf 9150539923744552026166) (lf 3557187619) (lf 3557187619)) (node (lf 14832853197) (lf 1130534357749841932) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 101165405241370) (lf 3506491) (lf 3506491))) (node (node (lf 3556974613) (lf 119852807749672) (lf 3556974613) (lf 3556974613)) (node (lf 14161584323) (lf 125352782102586) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1103492970386636836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 122058542669978) (lf 918828889097732140) (lf 122058542669978) (lf 122058542669978)) (node (lf 120410282221763) (lf 9150593976835685220424) (lf 120410282221763) (lf 120410282221763)) (node (lf 958565) (lf 1130534361507938372) (lf 958565) (lf 958565)) (lf 119856096297018)) (node (node (lf 90068884478223274941366282) (lf 112158642372660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1117012562409242714) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 6272586616372495335436) (lf 3227907) (lf 3227907)) (lf 123154363039840))))) (node (node (node (node (node (lf 548869) (lf 1117019159478976523) (lf 548869) (lf 548869)) (node (lf 94569476931722) (lf 1117009263874179124) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726248130400632900) (lf 1026943868799320160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3449251) (lf 738667310608580620) (lf 3449251) (lf 3449251))) (node (node (lf 1155211) (lf 8412616101106624823320) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 981884781439172662) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1130496974890811412) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375425) (lf 891797394520850458) (lf 3375425) (lf 3375425))) (node (node (lf 117108257235077) (lf 1026930672914726952) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 136347898544186) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801099) (lf 16845668388) (lf 61030076801099) (lf 61030076801099)) (lf 3473789)) (node (node (lf 794641) (lf 9150539918246993887276) (lf 794641) (lf 794641)) (node (lf 981897982089117834) (lf 1026930674659786824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 1130534361642156102) (lf 2007253) (lf 2007253)) (lf 7114014727))) (node (node (node (lf 1335435) (lf 774702703086764056) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 1117019159478976564) (lf 97318390243469) (lf 97318390243469)) (node (lf 16510501062) (lf 137999850315814) (lf 16510501062) (lf 16510501062)) (node (lf 3162391) (lf 6272586620770541846548) (lf 3162391) (lf 3162391))) (node (node (lf 647215) (lf 954846692342661144) (lf 647215) (lf 647215)) (node (lf 105015642841255) (lf 112155286831162) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321437) (lf 137999715434518) (lf 15101321437) (lf 15101321437)) (node (lf 3342675) (lf 12349472816) (lf 3342675) (lf 3342675))) (node (node (lf 5972893719) (lf 1026943867054456872) (lf 5972893719) (lf 5972893719)) (node (lf 125907571875973) (lf 981901273039798336) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941677) (lf 1130507971483648042) (lf 1941677) (lf 1941677)) (lf 1008889888475185176)) (node (node (lf 15235080355) (lf 900819985864507444) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 8412724216084984234060) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 5460866824533992112136) (lf 206716307161204) (lf 206716307161204)) (lf 125351036977163))) (node (node (node (lf 10000343173) (lf 83571339853848) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 954863182198341686) (lf 7449468971) (lf 7449468971)) (node (lf 51133398212635) (lf 134702523547656) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227943) (lf 12349243412) (lf 3227943) (lf 3227943))) (node (node (lf 7600842271574581133446) (lf 94566456066088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104751532957843482) (lf 109959619084346) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134604257418382426180) (lf 1130493676758532122) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490145) (lf 13154058308) (lf 3490145) (lf 3490145))) (node (node (lf 50031738740763) (lf 94565113954348) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503794375) (lf 123153758814272) (lf 15503794375) (lf 15503794375)) (node (lf 140753462198448) (lf 1130525564072607792) (lf 140753462198448) (lf 140753462198448)) (lf 1116987274916986924)) (node (node (lf 125355869642914) (lf 7114014772) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 9150566961834990714964) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 7305604282303086018568) (lf 2105595) (lf 2105595)) (lf 109960491941960))) (node (node (node (lf 1630343) (lf 1008889885857628184) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 7822338321638029361206) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869909) (lf 1130500272888872972) (lf 6241869909) (lf 6241869909)) (node (lf 3473717) (lf 7305649328194964455450) (lf 3473717) (lf 3473717))) (node (node (lf 1812127763) (lf 1116992771199516712) (lf 1812127763) (lf 1812127763)) (node (lf 4362592305) (lf 1035947767908483130) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012121219142) (lf 16845586458) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391859)) (node (node (lf 253975) (lf 94565114052652) (lf 253975) (lf 253975)) (node (lf 50033081294923) (lf 8412670170690432434248) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 1130525565012131902) (lf 2023651) (lf 2023651)) (lf 100064886734902)) (node (node (lf 1035927981061849222) (lf 1026930672914726964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107586627) (lf 8412724223781565628506) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 111059801817096) (lf 69826438225983) (lf 69826438225983)) (lf 1008926172627337306)))) (node (node (node (node (lf 548883) (lf 136348770959466) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 1035947767908483124) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 1117015860944126048) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 792710506137124876) (lf 3211529) (lf 3211529))) (node (node (lf 1155085) (lf 7822338305145354944536) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 8486511180285328752694) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12913288357382577569822) (lf 1130507970007253012) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3547567) (lf 12349374500) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 1008918473160097832) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042054213) (lf 1008916274136809536) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261609002) (lf 1130500274633703462) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3383707)) (node (node (lf 1335331) (lf 8412724198492798189612) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 1117002667207360584) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 16443326538) (lf 8121147447) (lf 8121147447)) (lf 136348770959418))) (node (node (node (lf 1597603) (lf 9150359763266782461976) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 100059853570102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769429) (lf 138002266234954) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 828752501322055700) (lf 3293463) (lf 3293463))) (node (node (lf 1302673) (lf 1008889886529028120) (lf 1302673) (lf 1302673)) (node (lf 1107989974287311014) (lf 125351036977210) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6913040483) (lf 16443179030) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 909831590682116158) (lf 3473749) (lf 3473749))) (node (node (lf 5972893705) (lf 1117018059967332392) (lf 5972893705) (lf 5972893705)) (node (lf 125908377182341) (lf 116555346772032) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 134701583630378) (lf 1957999) (lf 1957999)) (lf 83571944439832)) (node (node (lf 29139809902627) (lf 1008906378532012084) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989319) (lf 1008918475173527628) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 76974940848136) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9329000512))) (node (node (node (lf 11074117765) (lf 7527091320773662916632) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1035927976698970166) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357961242) (lf 1130514566271811592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244331) (lf 909808494495481876) (lf 3244331) (lf 3244331))) (node (node (lf 139273) (lf 109955995041832) (lf 139273) (lf 139273)) (node (lf 35738356244535) (lf 1026932871938015290) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382180388) (lf 134702523695130) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457381) (lf 130855172161606) (lf 3457381) (lf 3457381))) (node (node (lf 119857170497674) (lf 8264961094718503436332) (lf 119857170497674) (lf 119857170497674)) (node (lf 1646665) (lf 1117019159478976576) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 134702926594110) (lf 974899) (lf 974899)) (lf 9328656436)) (node (node (lf 125355869642884) (lf 112155286831156) (lf 125355869642884) (lf 125355869642884)) (node (lf 1843407) (lf 1008922871877861460) (lf 1843407) (lf 1843407)) (node (lf 2105589) (lf 91268592222216) (lf 2105589) (lf 2105589)) (lf 1008918473160097803))) (node (node (node (lf 79791760605864921497911300) (lf 83571339903000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132681310224) (lf 918834386655871030) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321741) (lf 1130511268005314572) (lf 6510321741) (lf 6510321741)) (node (lf 3408183) (lf 747682206444732442) (lf 3408183) (lf 3408183))) (node (node (lf 12013707411) (lf 123151745237032) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 1026943867054456890) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1130496975964553252) (lf 127008828350631) (lf 127008828350631)) (lf 3408249)) (node (node (lf 4228112411) (lf 8265042159511796252716) (lf 4228112411) (lf 4228112411)) (node (lf 58829979639883) (lf 8265123239698251857992) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (lf 1008906381149601846)) (node (node (lf 22542605918217) (lf 954875276826345524) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 1008926171754922074) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544365527102) (lf 828743704692031500) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 119856096428122)))) (node (node (node (node (lf 1138821) (lf 136348771008632) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786243596) (lf 1026943867054456884) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1098995421161226388) (lf 1117018059967381604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 12349177868) (lf 3178765) (lf 3178765))) (node (node (lf 112711552835717) (lf 9150503878454858579992) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680279) (lf 1026920777712959542) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967070927) (lf 134700107235348) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 12349390886) (lf 3227975) (lf 3227975))) (node (node (lf 10256632915856673923090) (lf 1008922871206674472) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 125907571876035) (lf 109959619084352) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742821) (lf 1130514568285077542) (lf 7315742821) (lf 7315742821)) (lf 3506559)) (node (node (lf 3422904355) (lf 1026915280154820652) (lf 3422904355) (lf 3422904355)) (node (lf 13758980293) (lf 954875278302806092) (lf 13758980293) (lf 13758980293)) (node (lf 16712130791) (lf 2056280) (lf 16712130791) (lf 16712130791)) (lf 112159514787904))) (node (node (node (lf 1409359877) (lf 918817891967991832) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1008906378532044854) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865689) (lf 1130480481410842632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391773) (lf 828755799856988180) (lf 3391773) (lf 3391773))) (node (node (lf 1433739) (lf 1035911485635477528) (lf 1433739) (lf 1433739)) (node (lf 16644513974) (lf 8456241210) (lf 16644513974) (lf 16644513974)) (node (lf 15504023779) (lf 138001997414422) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 13557497930) (lf 3359067) (lf 3359067))) (node (node (lf 12349284500) (lf 8456585256) (lf 12349284500) (lf 12349284500)) (node (lf 8412670172895966150788) (lf 1026940568519524416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291503) (lf 16845717546) (lf 69826438291503) (lf 69826438291503)) (lf 7113867275)) (node (node (lf 55528357437477) (lf 100064014286900) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695943) (lf 1035940071595622476) (lf 1695943) (lf 1695943)) (node (lf 1040507) (lf 666607517547266056) (lf 1040507) (lf 1040507)) (lf 9060728896))) (node (node (node (lf 13221798021) (lf 8412535036313332006936) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 7527172402059630149686) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350171) (lf 16845438984) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522861) (lf 84668301131798) (lf 3522861) (lf 3522861))) (node (node (lf 11879456909) (lf 125351036878888) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705591) (lf 981901273039798330) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 1130511268944838682) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391851) (lf 15972810840) (lf 3391851) (lf 3391851))) (node (node (lf 761883) (lf 981879282807029804) (lf 761883) (lf 761883)) (node (lf 48933166948361) (lf 7822338331533634011208) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 2007224) (lf 811059) (lf 811059)) (lf 123154362794036)) (node (node (lf 88859811084653856798556166) (lf 125351036977204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101173905) (lf 9150611997831264501844) (lf 15101173905) (lf 15101173905)) (node (lf 2007261) (lf 101164197281800) (lf 2007261) (lf 2007261)) (lf 1008922873824018516))) (node (node (node (lf 7379382255801213173892) (lf 981868287690801176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 8412670160794827784246) (lf 1466419) (lf 1466419)) (node (lf 761933) (lf 1130525561656688652) (lf 761933) (lf 761933)) (node (lf 3391803) (lf 96767358402586) (lf 3391803) (lf 3391803))) (node (node (lf 945853788618653843) (lf 8456192040) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 97322144410151951708749891) (lf 123153758814266) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1108016365720846534) (lf 1103489671851704356) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506553)) (node (node (lf 12819095707) (lf 7822338316140471222316) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 8412724213885960978504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 16443277380) (lf 1728691) (lf 1728691)) (lf 4295442443)) (node (node (lf 58827831877675) (lf 1035940071326974004) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728707) (lf 1035947768177016922) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 891789696731103244) (lf 3187075) (lf 3187075)) (lf 1117015861950873696)))) (node (node (node (node (lf 1204359) (lf 954846689523728408) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 123153758814260) (lf 103915460059301) (lf 103915460059301)) (node (lf 16577716423) (lf 1117019159881777254) (lf 16577716423) (lf 16577716423)) (node (lf 3211535) (lf 9395961868) (lf 3211535) (lf 3211535))) (node (node (lf 918828891648401546) (lf 8412670144302153367576) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512784544503578646) (lf 1035927978309894198) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338141) (lf 16845537300) (lf 6510338141) (lf 6510338141)) (node (lf 3195211) (lf 11140792358) (lf 3195211) (lf 3195211))) (node (node (lf 1677910037) (lf 1035947767908483112) (lf 1677910037) (lf 1677910037)) (node (lf 117111747322053) (lf 1026932871938015296) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693613) (lf 16845684774) (lf 7315693613) (lf 7315693613)) (lf 83572212318232)) (node (node (lf 12013838499) (lf 1035922480751755308) (lf 12013838499) (lf 12013838499)) (node (lf 13758931085) (lf 8412697194487219961932) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 16846143582) (lf 16577781943) (lf 16577781943)) (lf 116557561364544))) (node (node (node (lf 4630618117) (lf 1026904284635496472) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 1116992771199549494) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 1130493675550572552) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 855785094202769428) (lf 3244321) (lf 3244321))) (node (node (lf 1695879) (lf 819749693805658152) (lf 1695879) (lf 1695879)) (node (lf 34638576115739) (lf 1008916274136809530) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007331) (lf 138003608223766) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 12751405118) (lf 3539291) (lf 3539291))) (node (node (lf 1269787) (lf 918828887084269612) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 1026943867054456896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2105583) (lf 1103489672657010736) (lf 2105583) (lf 2105583)) (lf 900814492534374444)) (node (node (lf 88255274378863047984037892) (lf 119852807700532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972619) (lf 112158642618444) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 882780298318888968) (lf 2056411) (lf 2056411)) (lf 109960223342664))) (node (node (node (lf 319495) (lf 900803493190123544) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 8412616117599299239990) (lf 16040452263) (lf 16040452263)) (node (lf 9224362949183415074970) (lf 1130488178260787212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309873) (lf 1507350) (lf 3309873) (lf 3309873))) (node (node (lf 1450129) (lf 954863182198259752) (lf 1450129) (lf 1450129)) (node (lf 12819284126) (lf 1117009263874179130) (lf 12819284126) (lf 12819284126)) (node (lf 61029808365607) (lf 134700509888538) (lf 61029808365607) (lf 61029808365607)) (lf 3539307)) (node (node (lf 761869) (lf 954857684640202796) (lf 761869) (lf 761869)) (node (lf 13490512009) (lf 918844282260521032) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 1130512370872401982) (lf 2007267) (lf 2007267)) (lf 136347495333899)) (node (node (lf 127005875298467) (lf 8456241204) (lf 127005875298467) (lf 127005875298467)) (node (lf 1843345) (lf 1035944470984310868) (lf 1843345) (lf 1843345)) (node (lf 1810621) (lf 107761266884616) (lf 1810621) (lf 1810621)) (lf 1117009264881107028))) (node (node (node (lf 106507) (lf 1116976278525181976) (lf 106507) (lf 106507)) (node (lf 3557187603) (lf 954863185017077814) (lf 3557187603) (lf 3557187603)) (node (lf 15101305045) (lf 137998641578004) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 12349292570) (lf 3522875) (lf 3522875))) (node (node (lf 5704458261) (lf 123151745286184) (lf 5704458261) (lf 5704458261)) (node (lf 15235326147) (lf 126450951569466) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084363) (lf 1130514568150859812) (lf 61030211084363) (lf 61030211084363)) (lf 3375485)) (node (node (lf 794655) (lf 9150503889449974857772) (lf 794655) (lf 794655)) (node (lf 8043708269824413548682) (lf 1008916276150272072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958549) (lf 1130514570432561222) (lf 958549) (lf 958549)) (lf 123154362794042)) (node (node (lf 90068884532267570048622602) (lf 981901273039798324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 119855224012890) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 828747003226963980) (lf 3252619) (lf 3252619)) (lf 123153758814219))))) (node (node (node (node (node (lf 155659) (lf 126452293746699) (lf 155659) (lf 155659)) (node (lf 95668988559498) (lf 116556688949300) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726248130400632852) (lf 1035951066711900256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3547567) (lf 7305658327697637818380) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 900803495471939608) (lf 1269899) (lf 1269899)) (node (lf 100067571941522) (lf 9150566945342316298294) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451407) (lf 134702523645972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408193) (lf 909811793030365210) (lf 3408193) (lf 3408193))) (node (node (lf 83572884127876) (lf 1117002666804314152) (lf 83572884127876) (lf 83572884127876)) (node (lf 1613893) (lf 918844280247222336) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1103512761596231716) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 794689) (lf 8486484153190006341676) (lf 794689) (lf 794689)) (node (lf 1679437) (lf 1035937873914544200) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 134703731114058) (lf 2023543) (lf 2023543)) (lf 7114014731))) (node (node (node (lf 1597579) (lf 7379472332187444281368) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 136347495776308) (lf 103915728511117) (lf 103915728511117)) (node (lf 16510599366) (lf 138000118751274) (lf 16510599366) (lf 16510599366)) (node (lf 3211543) (lf 828747003763834900) (lf 3211543) (lf 3211543))) (node (node (lf 81605370723245044590002182) (lf 981868288764755992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855785096552530086) (lf 116553870213178) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 17248821471) (lf 137999849668630) (lf 17248821471) (lf 17248821471)) (node (lf 3375445) (lf 104465416306736) (lf 3375445) (lf 3375445))) (node (node (lf 48929945346057) (lf 123152416636968) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377247941) (lf 1008922871206674496) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 1130511270018580522) (lf 15906676941) (lf 15906676941)) (lf 1026904286984699928)) (node (node (lf 12013887651) (lf 918834384642424884) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 8486511192379956658252) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583256) (lf 630578716099051528) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125353654517824))) (node (node (node (lf 11074084997) (lf 819738698957897752) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 981884780365217846) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 138001058430984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 855765298966937620) (lf 3260711) (lf 3260711))) (node (node (lf 1187857) (lf 100059182432296) (lf 1187857) (lf 1187857)) (node (lf 11585104749883086422042) (lf 954875276826345530) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134604257418382426148) (lf 1130494776270176282) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3514795) (lf 111063962566726) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 1116987273641361452) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503777987) (lf 125351439925312) (lf 15503777987) (lf 15503777987)) (node (lf 1007735) (lf 16443113520) (lf 1007735) (lf 1007735)) (lf 3892740107)) (node (node (lf 1026915284114751620) (lf 136347495383092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101190349) (lf 981901275455766612) (lf 15101190349) (lf 15101190349)) (node (lf 2056429) (lf 693629115311538184) (lf 2056429) (lf 2056429)) (lf 954875276826345483))) (node (node (node (lf 1122313) (lf 1026904284635545624) (lf 1122313) (lf 1122313)) (node (lf 91880723694654925561987088) (lf 8043699250522946633782) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869901) (lf 134702523580428) (lf 6241869901) (lf 6241869901)) (node (lf 3506485) (lf 738675007189975066) (lf 3506485) (lf 3506485))) (node (node (lf 3422773267) (lf 4295442472) (lf 3422773267) (lf 3422773267)) (node (lf 175926223028272) (lf 119853881704506) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 1130534358689366042) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424627)) (node (node (lf 516127) (lf 1116987273641459756) (lf 516127) (lf 516127)) (node (lf 58829174317131) (lf 954873079279550536) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023635) (lf 16443228222) (lf 2023635) (lf 2023635)) (lf 100059853537291)) (node (node (lf 1035927981531652230) (lf 109958276907060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107586579) (lf 8486511200076538052698) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902529118) (lf 9127526408) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1035947770123173978)))) (node (node (node (node (lf 548899) (lf 8456585227) (lf 548899) (lf 548899)) (node (lf 59926672416811) (lf 119853881704500) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330671253) (lf 123153758896224) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 855785093665898508) (lf 3227913) (lf 3227913))) (node (node (lf 24740152582149) (lf 8043699234030272217112) (lf 24740152582149) (lf 24740152582149)) (node (lf 1387172460461588500) (lf 1008906379203444790) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321435) (lf 1103489670777962516) (lf 15101321435) (lf 15101321435)) (node (lf 3391811) (lf 108862657576996) (lf 3391811) (lf 3391811))) (node (node (lf 116558434312324) (lf 1026932871938015272) (lf 116558434312324) (lf 116558434312324)) (node (lf 55531042086981) (lf 1026930672914726976) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288167125515646877738) (lf 1130507971215212582) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408255)) (node (node (lf 2617548835) (lf 1008900881645305900) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285601153092) (lf 8265096220299510841420) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523800679) (lf 16845979722) (lf 8523800679) (lf 8523800679)) (lf 9329164346))) (node (node (node (lf 7158066364012550996100) (lf 83566776451096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 900819985864540214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287332377) (lf 138003608412254) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 738671708655091732) (lf 3195163) (lf 3195163))) (node (node (lf 1433745) (lf 9150593950447406153752) (lf 1433745) (lf 1433745)) (node (lf 1107989974220161190) (lf 126450682822714) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181475939) (lf 16845832214) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 104465953390654) (lf 3490133) (lf 3490133))) (node (node (lf 101715094446217) (lf 125352782102568) (lf 101715094446217) (lf 101715094446217)) (node (lf 7822338331541218279556) (lf 1117009263874179136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324327) (lf 138000118513706) (lf 69826438324327) (lf 69826438324327)) (lf 4295294987)) (node (node (lf 55528088969251) (lf 1026920777309929524) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731143) (lf 1026932872340865100) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 5682263782215928414216) (lf 136905708437688) (lf 136905708437688)) (lf 136348502523968))) (node (node (node (lf 13221601413) (lf 7822239225953552613400) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 100062672191542) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357895706) (lf 137997836812296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260715) (lf 9932832788) (lf 3260715) (lf 3260715))) (node (node (lf 3288473609) (lf 116553870114856) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956091) (lf 112157300195386) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 138001058578458) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506533) (lf 13556711498) (lf 3506533) (lf 3506533))) (node (node (lf 981871590588432522) (lf 8412535047308448284716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 136347495776320) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007715) (lf 138001998348358) (lf 1007715) (lf 1007715)) (lf 109960223064116)) (node (node (lf 1368103) (lf 116553870213172) (lf 1368103) (lf 1368103)) (node (lf 15101173961) (lf 9150593983432754987092) (lf 15101173961) (lf 15101173961)) (node (lf 2105565) (lf 765686709349597192) (lf 2105565) (lf 2105565)) (lf 112157300195339))) (node (node (node (lf 79791760605869320014209030) (lf 900803493190172696) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702701) (lf 918834387998048310) (lf 11879702701) (lf 11879702701)) (node (lf 794717) (lf 1130512367516958732) (lf 794717) (lf 794717)) (node (lf 3424567) (lf 7305676349792728727578) (lf 3424567) (lf 3424567))) (node (node (lf 14161191059) (lf 125351036928040) (lf 14161191059) (lf 14161191059)) (node (lf 5570601027) (lf 1035951066443415610) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941383) (lf 1130500274499485732) (lf 135805726941383) (lf 135805726941383)) (lf 3424633)) (node (node (lf 6375596059) (lf 900814490588217388) (lf 6375596059) (lf 6375596059)) (node (lf 58829979607107) (lf 8412697192288196706376) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 134703328460868) (lf 2056371) (lf 2056371)) (lf 1116992772206690358)) (node (node (lf 26940786663433) (lf 981896874993221684) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 1026940568922259546) (lf 14295916739) (lf 14295916739)) (node (lf 2105593) (lf 7010429357724455305228) (lf 2105593) (lf 2105593)) (lf 119855828156506)))) (node (node (node (node (lf 1204357) (lf 774702701744554008) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 1035951066443415604) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 125352782151780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 855760900920426508) (lf 3195149) (lf 3195149))) (node (node (lf 774698310208405636) (lf 918817895323631640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 1026920779055136822) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070879) (lf 137998642118676) (lf 14967070879) (lf 14967070879)) (node (lf 3260743) (lf 104464745218086) (lf 3260743) (lf 3260743))) (node (node (lf 10256632915856673923078) (lf 116555346772008) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 117111747289283) (lf 954875276826345536) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315742797) (lf 137999850078246) (lf 7315742797) (lf 7315742797)) (lf 3539327)) (node (node (lf 6644129827) (lf 9150611975841031946284) (lf 6644129827) (lf 6644129827)) (node (lf 13758980237) (lf 9150539935839179931724) (lf 13758980237) (lf 13758980237)) (node (lf 2040055) (lf 134706147213400) (lf 2040055) (lf 2040055)) (lf 116553870213127))) (node (node (node (lf 2483101701) (lf 954846689523826712) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1026920777309962294) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 1103463281693196296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 765693306419363860) (lf 3490077) (lf 3490077))) (node (node (lf 1695883) (lf 1116976278525526040) (lf 1695883) (lf 1695883)) (node (lf 136351858475160) (lf 918844280247222330) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789635) (lf 138002265882646) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 1507416) (lf 3391835) (lf 3391835))) (node (node (lf 101165338624136) (lf 136347898544168) (lf 101165338624136) (lf 101165338624136)) (node (lf 1630279) (lf 119853881704512) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 1130534359763107882) (lf 16040911055) (lf 16040911055)) (lf 9329000488)) (node (node (lf 29139809902597) (lf 4295442484) (lf 29139809902597) (lf 29139809902597)) (node (lf 1827023) (lf 9150621000632472748108) (lf 1827023) (lf 1827023)) (node (lf 1007723) (lf 8191020976244990836744) (lf 1007723) (lf 1007723)) (lf 8456241163))) (node (node (node (lf 1105927) (lf 819738702179123224) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 7822320307239519846454) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029675210) (lf 1130534357481406472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 11811553302) (lf 3178801) (lf 3178801))) (node (node (lf 1187981) (lf 7113965608) (lf 1187981) (lf 1187981)) (node (lf 96111964126363120197550110) (lf 1008922871206674490) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074083391570215076) (lf 1130512368456482842) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441003)) (node (node (lf 1812111373) (lf 1008900880973905964) (lf 1812111373) (lf 1812111373)) (node (lf 1477229061188648968) (lf 8043699260418551283784) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 679987) (lf 2056376) (lf 679987) (lf 679987)) (lf 123151745187851)) (node (node (lf 88859811120682653817520134) (lf 126450682822708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679505) (lf 1026937271729553492) (lf 1679505) (lf 1679505)) (node (lf 2007229) (lf 12349145096) (lf 2007229) (lf 2007229)) (lf 1008922874092453972))) (node (node (node (lf 900799099506311300) (lf 1008889885857677336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 8486457137089800208438) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 16442818572) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 855785094605422618) (lf 3440955) (lf 3440955))) (node (node (lf 1220629) (lf 109955995140136) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 125351439925306) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 1130511269615927332) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539321)) (node (node (lf 14966579355) (lf 8265060173910305767468) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 8486511190180933402696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 16845930564) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9328656442)) (node (node (lf 58827831861283) (lf 112157300195380) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728659) (lf 9150621008329054142554) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 76971719704588) (lf 3195139) (lf 3195139)) (lf 1117015860944044043)))) (node (node (node (node (lf 1335431) (lf 83569997578264) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1035953265466703924) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254830104774) (lf 136347898544234) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244303) (lf 1071933684510818316) (lf 3244303) (lf 3244303))) (node (node (lf 918828891447050372) (lf 8486457120597125791768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512780695877238806) (lf 100064014712886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338137) (lf 1130534358286712852) (lf 6510338137) (lf 6510338137)) (node (lf 3391821) (lf 96768432144426) (lf 3391821) (lf 3391821))) (node (node (lf 13745439023113) (lf 119853881704488) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 112157300195392) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315497005) (lf 1130534359494672422) (lf 7315497005) (lf 7315497005)) (lf 900803497418096664)) (node (node (lf 15235063971) (lf 1116987273641803820) (lf 15235063971) (lf 15235063971)) (node (lf 14832738445) (lf 8486484170782192386124) (lf 14832738445) (lf 14832738445)) (node (lf 2023607) (lf 1130534363252768862) (lf 2023607) (lf 2023607)) (lf 123151745286151))) (node (node (node (lf 2483200005) (lf 1035911484024455192) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 100064014319670) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449987481624) (lf 1130494775062216712) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3277089) (lf 882806691967041556) (lf 3277089) (lf 3277089))) (node (node (lf 1433759) (lf 94562295316520) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 1026930672914726970) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 2007062) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277151) (lf 8191246189211708604484) (lf 3277151) (lf 3277151))) (node (node (lf 3959644179) (lf 954857684640104492) (lf 3959644179) (lf 3959644179)) (node (lf 12027736546106405347334) (lf 1035951066443415616) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1958065) (lf 1130512369932877872) (lf 1958065) (lf 1958065)) (lf 918828891312324652)) (node (node (lf 125905692565667) (lf 123151745237044) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 1117004866230616140) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 891787497707847688) (lf 1007725) (lf 1007725)) (lf 1117002667811340360))) (node (node (node (lf 581639) (lf 918817891968040984) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 900819988146356278) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956382669815962) (lf 1130493675819008012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375413) (lf 12751192086) (lf 3375413) (lf 3375413))) (node (node (lf 1204243) (lf 1008906378532012072) (lf 1204243) (lf 1204243)) (node (lf 12819218590) (lf 116556688949306) (lf 12819218590) (lf 12819218590)) (node (lf 65428391780391) (lf 137999044771866) (lf 65428391780391) (lf 65428391780391)) (lf 3285391)) (node (node (lf 1279072873453092876) (lf 981879282807078956) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13490495625) (lf 9150503904843137646664) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 1130514569895690302) (lf 2007251) (lf 2007251)) (lf 136348770959412)) (node (node (lf 127005875364007) (lf 918844280247222324) (lf 127005875364007) (lf 127005875364007)) (node (lf 1008919579920498832) (lf 1117009263874359380) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 9445858999802391134396) (lf 891787498916200456) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 1117009265149542484))) (node (node (node (lf 221195) (lf 83571339952152) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 8265123229802647207990) (lf 3959873587) (lf 3959873587)) (node (lf 15101305037) (lf 1130488178797658132) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 855768597501820954) (lf 3244351) (lf 3244351))) (node (node (lf 3556941829) (lf 125351036977192) (lf 3556941829) (lf 3556941829)) (node (lf 13624729795) (lf 1117019159478976570) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084331) (lf 134701180977188) (lf 61030211084331) (lf 61030211084331)) (lf 3391869)) (node (node (lf 532505) (lf 8265096202707324796972) (lf 532505) (lf 532505)) (node (lf 927853687049044106) (lf 8486529204579442917448) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958517) (lf 1130525565549002822) (lf 958517) (lf 958517)) (lf 123154631229498)) (node (node (lf 90068884532267569981440010) (lf 1008922871206674484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369429) (lf 1117012562812010586) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260675) (lf 7010456379322219577356) (lf 3260675) (lf 3260675)) (lf 125351439925259))))))
set_option maxRecDepth 524288 in
private def p29267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c68a4fff8b7a0eac1d78d151e42344a7e5c05b1f953fde06f80e51fed3ff614481a505853fee38686729ff313846c14ff79f22331a7fac5bd01163c841c0839718dd3fce2bf82891e8a16927f8c5c70b8a15127f7c03500d13fb668a84e11af93f3e7e780928c2f1bec30b4f6f9ede09a2775c5590b863bac37146098c1217aa7f5c5790c123d1a2fec0d71f1d17e6104808300ba187430f85f90bfa1a7432281d903aa0a440078f5d05c60dc405a8387012202746314fe98df6192a7e8cfd10c893c7668a8c4d1fb6033c78e4fe78c361be430a4f6d810a3db27c2c3b31f093f961d583af1af93f1630f80a68beb029c30d861f0bea17f430586951f8a01b27f1c6e90d291a6632486c10d313f8630082689fbf017402f8d129fbb06341034fdb832607527e6c4e11f8d3e1604285bd1f093f1e178834099173d2c12b8029040d07362de83ab075e35047908d3e8137026c7cf81cd1f62322c6914d398c520442645cda31f62096c03180811a720b6c16f8291015a05840bc8175195e3f1c7e6811b023a01cc0228c8a9fb3335c7908cd89faf01a400081109f9f185c32cc6fb0cb134e67d88d389f830ecc0624fb982a6319204dc25b00c6026c0cc8fc10136096c6d18fb91f0e05840bc817505b60a447e74fd39fa6029a7eac6e90c513f3e0428fb71f7e34e47e7804d00c601cc08d8fc7847e32bc667805b01ca03440888fc71fa718a47e8c6e90c3d3f3e7df8caf1f9b311c02d823f019e333c7e3812301ca188478981109f97029c30f85fd0c52046232ec0a70c4609ae13586018c0219727e4c16b02de32f27e2c00506793efe03f808119913ef60cc804d0385026e12d809b05bd3eee664816b1951320637c862481373ef42e585c704b602147db822d00c6368c056816102f205d47df8081048a320404d81e105463eec7b6c043012d32060318cef194a331468080d107623e5408d811d0246320461e804b00e5026e6d1825b010a3edc7de8fbf048a02040ba817902c202b42e585c7045a16f47e28ccb195635141d88f6d1886010c04d83971a82141c223891e9f2b016c7ca4f6d80b600dc066812300d2029c7b6860a9f8b368c12d80851f6e3ef47df817902c2018c1058fc101a209140408fc50cae17d430d8fc7995e354c02d83b1014d3f1612282689f87096c0318fc1854607827dfc25b00c607841518d229f7b00642e585c704b602147db822d1f72025a7ddcd3903e2311a7dcc0ad05bd33de67b8c3d06a233e27dbc1a1040d3ed61ac83309f670644040839d072e35ec6c8804105da00427d8c2a305b53ebe12b82de9f5b029c30f85fd0c8a3dcc7d5c29105b53e1e12d82de8c873e1c3214fa982d604427d3c25b05553e962fa862502253e8e37c86429f4301840394f9f8b96171c11882350112095c7cd4f9d846a3e6e0cd82069f331bec30e4f9784a20b7a7b5cf6b02a6021463d4f9581ca3e4e053861f0bfa18a40894f9182ea3d2a7c7c04d012d3e3631586df0c8d3e2e08880691f1318947c3c6f90c15073604481cc9f0b0e5c1c04f838c0219227c0cf2108513dfe06880a69efb1c3c7bdc7010da93de632480a70c02188a0e6c257040507160e2801903993dde2de8f75810e052a7b9c19303a53dc61338f6f814e195c7b6c6f90c353dae0a88153193e31ec7b4c04b012d3d9e2de83ad07523d966c28f211b213d8e05c80bb05c53d8612885449ebf3d6c68445678ada159a7aec0ad015e0b8a7adc19903c13d5e0308f5680f3018403c4f5980c6096c0cc81e29eaf01dc7aac0ad015e0b7a7a9c02d03853bee0248efa9ea3034c03b4f4f8bd2182638586091e9b1bf42e14f4b8b7a053e043814e9dbf162476f4f498ada158c1a583c108450b762b6856308490b6e16e80bf05b53cd606082de8ce3161418e84810821181e3038670834b3cd433941a3834606942bb4f478b123ce2797cf2f0ce53d1637686618e021982302c6ef0c0a1a241734f438b3e16ae2c085ef0b553d060cf802e9e7f18243424f3d8b2217aa79dc6850cd71c343354f398b6a17aa79bc70b1e6b1c3432f4f0f8516198e2e18f0f0cc51b9e37385588d571bc435541c780a2071a799c6bb0d8e19ea798c6a70d6b1c3435a4f2f8e1a1baa796c5810b553cae37886629e5300a401584be9e4f1644168829a9e4b005c015832e9e47018406c80729e43022c1dd82ff070916c62f885b09e3f041c01481c89e3b09a478dc6430df2195a78cc0ad0162126278bc5970b5d3c56032859b06953c4e36f862a9e23170c3658f0f8de21c0a0cfc19d033e15da210c59b084201941dd834a9e1b165c2d54f0b878a0312784c5650ae2108a783c5950b5d3c162c085b09e07018406c80768acf158c2114427884e159c21044a7894e12942ef4f01989a111c6284eff884610842cd8efc9deb022c17c8ef49dfb0ed4032835905ee0d2a77dc06101b60d7c03b4ef980c20ed41ae834a9def018406d835f00e93bd61ca83b306f93bce2e182e70dfe1c043434ef188ce16e41b585171ddf112c776c5c30d6a3bae38686fc9dd315e42d284c71dcf1bb4364c7010d91194e2e186530dc21c12772c47f0bbd3b8e2dc846706d61142770c46308993b7e2d285e91dbb1bac76dc70d0e15169e2bc858d0b4d3b661f783f1005d3b5e2dd827f059a0b020f4c1a104aa07a22d1c5790b45) (ReplayFast.packedGroup 6 0x34c4066808104861d9c053861f0dd218a4453476782ee030405985bd208a1d9c6c55045818202fc1d383ab1afe367c80fc4f10a753f5e7eb81771b39406e2838d8a9faf3f5c004c0091a393f5e06080bf016616f47eb83a907620eb47b3853b09e21d9c6be4fd799823f5c34b86df0c56406c818901f1a69410e1258d36a03f3f5c34a86e90c3e058402c808104860334053501d85ca09b267bc0c10166016403385bd19fa3c841c28cf905d20be467b833a9faf3f5c14880c1017e02e405985bd03c200b41c28d8e9faf40c409e814b1fae141c69a4f5b817e02e47ad4fd785223f5a7afc291017e02e47af4fd7817e02e402c81e709b63f1c6d18f8b89e2360a7a5c1f11a091ede26d81e28ecf0e14015814c801302cc2de80090ece407c8228c5a8ecf05d40048cb1048e03343db856f0ac6073c1578059195607bc17287672085002606680090f6e04f40a5817702c2030405f80591e9607bc0f6904d19dd3d2e3db81611e96091c09181d980b20764360864903a6002c0018f8a80131edc0bb8161017e02cc02c904f1e96091c06680090246076436086491ee6074c7ee8d3083b30164309862d1fad00268278f4b048e1edc0b080c1017e016480e86df0c42191c0e981d90012136c053853b20930ec47b3501d8f6e41227e8cfd103b13d2e3db817502c2016480e80cd02463d2c034504f817e07b406687b7027a052c0bb816101820164823904da07e1b7c824504b8b7a2a241678a32a09318ac0b080590246045a823cd05205e34d2453c161016601642de8123114e04423dbc1750f6e0a5c6b447b782ea016465880cd048e411c82081ef05ca410c3ba82d50f6d410e0ba8cb105ca05dc65e904302c2029c30d86f90cae09b2823d01f18b602cc2de9045829a03ac0ac8c7ca03f05dc65e904302ea32c412380cd02c2016405f9045014e186c37c860b203e31f401a812900d207b465d8ca4a08b020403e8ca9206e316a821c5bd07520eb465b8f211969406e0ba812302c2016480d8c8d01c2044a80dc0b32035410669d8297195540fe12081930102188432380a703b6136c298853b1ece367a81ed025156133be6778d211f3702247cd503ba076339a817c19b205d40ee15f8d36a07309346855037810a086c1015035870e02627f3cfe7014d40ce69082bf1a7540c60448c7ea05f022410b82049f8706647e1473791ae1cda816c15318c118663078618a02f03940884fb7857e07e27c7c1751f2d3da604081f88e6b15e439a4c97859e0b9a645c24d040d052e67280670296407c09948b99ed214ea453c0df0299210638786758e0219d22f5cfd50c79052e672814b1f1e322c43d85eb05ce07c464b88408bd716f44538869117217242d985c50d0e1a2c380868d0cea1c5c161854d0bd6120c24284a911593e3e0948123203e31f27a5c60b0df2189408b4f3f85be05e42114ce180a2041a662ccc519bf035411282729977021406a82251f1d325e2d988b910d221ec1678ffc991722e443482cf10f531fe0d08255040d313e2d28c2b8b861bb438086fe9203158c471c56d083d235e092812d18711cde65d8123189d1cd62c485a48e67322c68646b78e021ada377c58d0b491aa67ea864c8ce7098c296854488a71bc4377414b91e224d40a582cf1201052e33984530e6e16f46508175029519ce2298673103e049408e8cdf18fe325a342c7010d5119ce229890105b60a44478893502ca16f448f87350ade158c2d9873305be08dc12d82ab056240b449988d70ce619f42bc858904f21c34346865f0d0a1c5c14582e70bd6038406888e28e6716f448f89350b9217140ba817919c2121425489268dfb15fc13c828a88a7114c131890111e216cc79f901688a7334461585bd123e16cc69d845304123d2c692820f205a19cc38686fd0b86118c233892707a62442229cd3b01a2334465881650b7a247c49a87350b661ccc6928239203e3234070902d0cfa114c34687171f6d40b647885b3202d3ede2f485ed0b22238e2438fca8e6723c449a87370ade158c2d981f3058a19f4346871708a635ac2f482590b223edc15788e288a719f434687170d7a16f448f89350b661ccc1d883ab0bd6152c2294733847e1cd43998f6ea0570e146af5027840e3492812d027204a2c0a814cab1204f409c16682d516a1409e54f82cf149d3cfe1738f3f0ce540961688a3aa04709e414450219abe0eac6b54f4b810e08141018029017e3d2a80fc087203716f480d501d810e16f401a8c8d203703ac0a6501984fe0b541615017858609e446b470b8e1a1c2c7a350159992141c66c4f019e0230ea0a2c14509123382809c3b90189404611c823b1a153e461e284989ed313c42144c7f81d63e4262ec0ad01663da262ccc7f18b2054462e4c7f82b2054c63f4ffd8afe3ff27f8c06101b601ca2b3cff104be0b7c0bc85669ffb09e47fe500f82ca058c6504f1d89f63c8478e500d83f63e660538f990c953fc61318ff09ea30ebc1d583a500c23fd47f28c7106ba010c7a8500b8b7a34ac7908d289f5b017411f8faca013064c27081daa00f01747b981d909c234a2802c0e51f953fde0f581ef1879183e374860e9fdf01740f78fee9917026c64580d1194e05947fb4c8b80f601fc0408cc71a1605d46454ff78136329c7fb8da31ffe08fc16d82911f95400e02d8112a003)) (q (ReplayFast.packedGroup 6 0x187c3748629062232ba676c1af20d241942fa800903ae40c47df816100b234946b5824502a2054c0538c8d18d2187465d8c5d0df633cc10485f70c9640aa246c5e509193356104800903ae40c47df81f903fa0644684850719ed332e834906503ae002406080bf017202cc2de814b070a1edc17c8cd4990b0e1c1c04c6d9952316c6528c5d0d2306447eb431180b2048c08941af8012075c8188fbf20d2058402c90652086029c636814b20e234ac83782f10c3a1bec34e85f70c361be4348860b20d217d400481d720623efc05680b300b2054465d8c8519da012c01b8ccb0132349c1c3835106e20c440368141035e0042838d06518da052c00481d720623efc834816100b2410c053861d0df6192c15f907303f208248385073a0ca075c19b80bf017206342b5856309ea078a838c5f5202b02b405f82728297075c81880090296405467343778a0e0dda665c0ad0166332a837c1d7206200246628cc8a087090c8214c6da0d2419400481d720623efc0b080c1017e02e405980590b7a0e041c283951f0a31b469b8d2704961edc0534c6da0d200240eb90311f7e058405f80b900b2090c05387b718da3352836c33712011ede30f86e90d2a0ba4016805906a21edc19e506b82a631d2834d065066e00241d78fbd19ce3e14833c15318f5419629f85f4917332a409188b89aa73ec46a95063832e065428f8eea999f090c15f800d001e051c1b781fe8beb333c6a4429980b217d214ac299052a3baa830d0051951416e7908d8aa057075c8188d2500123efc06080b300b216f401b8191002207ec1748507205534e607286e91a71333e2e285c7199e15127f2c123202d3ef67f28d85074e36427a5c61b014d333e6678fd9041a08240eb905b1e963ef463c505b999e3f6410681d7018202fc29d84f1001240c47df816100b2360c82d8c79074e3e146c74fd983ae3d6e8188d34999f075c8188d350b8e075c2e590311fb208c47c280c1017e14ec2788ccf00123efc0b0805904723d6c0bc8d6920c20b9466b8cd9074e19727adc1d7018202fc29d84f1001240c47df816100b23d6c6bf8d8b074e3dba830c2390b8e075c2e590311fb208c47c280091f7e058402c85bd1ad20b9415f865d15522ac41b68d8e9fb3075c81880090ace35a46728d351ecf0b9415f8950999f075c00480c1017e333c1d883a9075a3f647b3853b09e235f482fc1531fe9333e2418009199e05ea82ed04d047a3492667c1d71f62075c81882db0522333c11c8d22999f00240eb90311f7e058402c80a70c3e1ba43148cc10246405c667505ba06234d411c80a70c361be432b901d1ad23ec46ab4f5b83ae00247a58d571eb60a8c0bd4fd98b7a0ea41d68fd8a0b33c846ae5057a0ae09241258d0ea0af347c1238d6aa0ab0b9459d5053841209a2828c15318e1413e0a98c6898db054c636504b8a0e2b9a7bccf7903a9075e0eb8cc0a08f0824101503f8a0e349278dc23b018202fc29d84db03aa3c6c13646e58e021b942ac50278c921b0431681189faf08240fc4fa58b7a412c16682d115d5196e2de8a4716760b5455441d78cb6075c68e40018002044a7c5c1ef1a9122e6072811283af3eac0eb476780b207b401b80688cb7196c7c581d68cb73e2c0048767024603340b080bf00b2331c6879017117218a463081510dd2320c33f8c5d0cb6342c12182d7857e0b5a7c5cf8b1a39196e1048059206e087c6868ce9047a07c401b826700d2183e307865a917300240a98cc68ecf1d9c14882db11723e2e14b8cef001233440728123019a058402c8f8b00d63e943054f8b815a02cc0188033007231a46658d5a9a0b02fc059818d0326409a677ccef1ab60d546b14cef8012334405680b302a2054c6468c690096332e1ce809891731d9c14882db1a1e0b341688009198e02b4059815102a6061c6418c6115ea012c04c8d17073a0f3c688835515891d9e68e81d7801233940b085310ece048c066805900fe405c312862b0df21b7c30586210c8e075c63288b9006607b40344531824603340f7823b03b1075e02c812302c2405c31586df0c8e189437c860b019a030405f8531199607640348249000600dc45381d709b614ea665c1ed208d33160a98c62914f34dc8178d088a6301640918161202e18ac36f864f0c8e188403f80cd018202b405f81930482029c0ed84db04e614ec10481fb03f240fc29882bf02f235aa3b3c123019a058405f80590ece01fc80b86250c561be436f860b0c42191c45381ef03da22e466f8d049173058406080bf19de064c12080a703b6073426d853b1a95229e09180cd02c2030405f805903b201a411d82410492000c01b8cef03ae40dc26d853b1a6d1d9e09180cd0012058405f876703b208ec1208ccb206e33223b3c009017e07bc0f68cc5199500260048177018202fc81887671172229c1d883ad1ece3e067c5853a917316f42b1856d0102020c7c08d2a914f40c40bb817502c201647eb8d25019a22e445380a6917340c406080bf0ac615b412588b91a6d229e6608123114d3f5e6608123019a3f5c660817502c2030405f80b9016601642de814d005200ac06f8385022218ac36f86210d2e029c121824503c6357c6b584db09e23f1c6ae504d848608e469d48a79fae33040b080590c3e1ba431481168ecf40c47eb8cc102ee05d40b080591aca) (ReplayFast.packedGroup 6 0xa6619b81d7995e34aa0a2c0e5052e3f2a063c5bd1a4e238c0a28f211afe031c0eb82991aca3f246cf8935048a0ebc03f80590326137c2708d531ef10a660eb807f02da0a620ebc0c903ad0a666cf82450b7a3c846bf83af01160164053861b0df2185414c8d451f0a0ecc6428c74853316f47908d011b3e35fc1d7824500b2029c30f86e90d2a0a6400484dd849e33b214ccd9f1afe0ebc02c8d1909c20cfa063cd2711c6367c2de81451e4235fc1d7808b00fe34c463f8d190492138406384dd1aca05b414c40c791c634c40a280cf018e09346a24299811631fc68c8d010b7a3c846bf8c930532354e0f78d449a0316f47908d7f06a23bd46b94c93801209346764145819a0512617c4e115f9084e1269036828b349c4718d9f1b160eac1098d6509ba34c42838145126b354c68c41459a4e238c6cf84dd1a6201fc09e84df1a8a07bc49a8fad028a23c226fc0091f2d13760048fae8427349c4718d9f075601fc02c816d0496029c30e86fb0c5e192c34e82132062324c69842139a4e238c6cf83ab00fe05b402c824b014e187437d864b1a32084c6988507057e064c0ff421391c634646938d9f075601fc0b680590496029c22284491eca35140f78212852713841a042138112092c053861f0dd2191461785b31ede0824102818d03363de40e98d0109be137414982131dd53d96044861d0df617dc30d86f90c2a238c03f8059049a40dc101820718ea08240c680331ebf360c1b48d4e990b08346428d8299df00dc0364ced811616f41d980dd19de0e12471c5630b7a33b479088e29b3b016468f8d851a9635ec0f7803906a201b2063c08b0012031c064814b040e007c7e04d838066024a676c4471b1d0efe04583bf0b7a33b2693cd271b3935de00482de9a9f05040084d279a4e030c05a8447028616f46c78f2107020e541e983d11a9e360c6b5c3511aed353e56284851579349e22380090b7a0ee46c7808b19db0e140108cec99ab0224103801f19a9348e638823119ef08347b34ced8b7a022c676838099ab172c2e380890406081c062819b19a933be01080c499db0f5c0624cd581ae08d2665c08904b2081c01685bd077e0e1209fc23d027d32be1dc856b0ac6022463f82590c6313e429d45f5a03e14fc69f41d79f0a31d20d7cf8518f5052e6988c63088e3e14695413f8a7e3482004c0cd03ae002406080bf0b7a04fc0d78cd71e42407c0a5448b998635ac07282bf028d06be832848b02f206bc09f800903ae40c47df8161018201642de8fd90bea1a447908c7d2042039415f8aeb15ce051c29986310f6e1ba40a9812306ce17ec3148c7b202e2b247d98f5e8d23417c7de45f59fb2419405f80c103ae04fc245817918ba06bc2fa800920623efc0b080ad00b216f4053861b0c3a1be437d860b0c5e192c34e8c990d223c8464680e5028e0afc6af8cef02460ddc002806a991b32c465b8ccf06ed1a466ae82bf0d21122e0eb90310916419405f80c1027e31746d182451f62348a245d06503ae17d409f8ccb035e00248188fbf02c20164053848b1f62368c00481d720623efc0b08059014e187437d869d035e16f46468cd51e4232bc00680e506ee32da657c009195e075a66ac13f1a9d32360eb90311a45122e31086df0d7e187437d869d0c9618bc7df8161015a02cc2de848b193233546ae8f2102a2054c6af8c8d18d2141c025903506e933562de82bf0d222bac5738f211977179480d4c999ad63dac15f8209028e002c0fc448b8b7a34946988d370bca122c0c38b3a992711a415f85b30a0e111c2248ccf160607f40ff8373185e17848314c91997a111c65b4c7d99860eac65b4c5d98ba090c1228d5d203e35aa62ed0311a4a34a480f9042835f06bc83281d7206204fc63680a50282050c2fa80091f7e058406080ad00b205440a98c7d07563fd465b8c9318e232ec62e8cfd041206440fc864d0dd218a41884c7d82a602940a081430f6e3dac63d836d06ca08241128acf03fa34247d9864d0dd217ea636d00b075634da0d7c1af02f2075c818906518da410c7eb4c6d8012075c8188fbf02c20164053861d0c3e1bec374864b0c5205040a185f50012075c8188fbf02c205440a9831118fa316c65d8c6c8d2305440a98c9118de32ec62e869119f106be00481d720623efc2fa813f1996058402c81af19da368c12280a70c3a1bec32585bd0286335464c8d7e99ab050c00481d720623efc2fa813f1996058402c81af19da368c12280a70c3e1ba431486950c3a1bec32585bd088e33dc790815102a6324c6388cbb19aa317267bc14102c20c4465a4ced83ae00240bd8fb1027e030405f901f1a9d332e2de853f209235fc822905a99333c840a881531b16326463a850718ba08240fe47b78b7a3d920d7d00b088e34c209fc00903ae40c47df816100b24194834813f19ce33246658245014d04fe0d7906503ae40c42de813f19da2b9c83681791a4a35ac3db85071abd33b68349065028233b40bc8d2719ed3f5e69282451ad5349e0eb903102c2030405980590b7a368c1228ca91a62111c1888d2b0c560e1436f82e905f21a5c19d83511a4d1ede00481d720623efc834816100b206bc8328d6b1a4a091405380c1017e02e405985bd070a1edc17c8d5a827f04fc676817920d933de67681d71f6241a40048cafa0623efc0b08059014e))) (q (q (ReplayFast.packedGroup 6 0x345c0f78fad00d200046544d1799563446072831089bf137c62fccaf0a5a0cfc0ca85bd1aba317c7909020995f368c6578da319df097c6bb4caf832a031c2de80090a7e0cfc03f8d0f1aba34ec79088e32022058c6af8cb11a4a30b41b680e503260c4431586df0c9e050c0ff4c7198ba30b262fd057185b065403f80591962358c072816b024e3e4a1b9cd5f1f0a413a19fc33705b90cee1d7833700b20cec17482f118463fb41b9833e984716f41c2c08b07090cee1d7805906760d041a984e11a2d031e1db80c6984308fc1248d0c832b03340ca48a7852e18c62838a3a86cb018c12780c483b315ac2b18630832b031c0ca81af811616f41de800909320f4c1c04195835e0afc0b680c700fe002402c85bd032a0e9424c849b032e0d946be8065196e362407281270226189431586f90dbe18ec32781d90316054c1728c711a8202141278d4e84a7097480f41d9996e0e9412182cb001215bc2b18d15055e064c14b81ff0eca28fc0ec853303de36441298d4086cb031c0d781950b7a00241d28499057e0d941b683d3159d138e157903c85270b9455842538ad6158c129853b1a9e13e20cbc3a71b1d06560d7824302da01fc02c80a70c3a187c37d86e90c5e192c34e8629032e065465b80e50226049c6c44197832e06bc121807f02da0164053861f0dd218a406382930daa229c65284e3028a32da453c25d1f011b5602c8cc301ca044c0938d9889c716f40638009052612640d7824300fe05b402c80a70c3e1ba432286290c3a1bec32582bf194a064c0ff836b028a330c27183d315a62a941688f8b1ee5138e12984e2828b05b403f814489c70b2c004856f0ac614fc6c280651a9e0abc66182970ec90a4e1e083c51b09065e0d7824300fe05b402c80a70c3e1ba434a861d0df61a74325862f057e031c24185b3052606546168373032e0cea1b9c3531b11065e325807f001e0bcc0ff846909fe3bba0cac2bf048605b403f85b308921114667850706e607fc3c481fd16060e1c28f8191032e065410485e101223bac6108c23009a027a149c4e31b1e06bc121807f02da0164053861f0dd21a5430e86fb0c9618bc667829304ba229a271cc5f035e090c03f816d00b2029c30f86e90c8a187437d864b057e031c24185b3195e34546a0819303de07fc0fc8fdb0a3212c428584e30daa1c0438785e711e932be0d7824300fe05b402c80a70c3e1ba434a861d0df6192c3178ccf06760d4c6ca4c5f98be093c6c78293835e090c03f816d00b2029c30f86e90d2a187437d864b0c5e031c667829298bf0cdc063856b0ac6317c6c883c50c63094c3184c5f835e090c03f816d00b2029c30f86e90d2a187437d864b0c5e031c667829304a6229e453833a852701641db833b06820d4c26d853b1b3106be0b680c700fe16f4149836301163c841de8381070a0e1c01682f918be31bc63f8ccb040e08141268209035e1edc6898d3f1ada07bc01c8ff51f9e35ca0d7c5bd1e420ebc6bd81af1b3a00e430c809298df3e146624c5f8b7a0ef4045838505f20ba40168f210596016462f8c7f1996081c82b824d014e186c30f86f90dd2182c34a8d9d18de3d7c6894c6f80b20cec1a0835109c2344262fc5bd00120ef4045838505d20d8c02c900b18be1a54374861f014e08dc1df9042852705b40638009027e32bc14983af1f7a0eac6368065011231fc63e8fff052e14c46a0824d1a9d0a4e657824b02da01fc02c80a70c3e1ba43148293206222e262fc05906760d4c6974293995e092c0b6893518be0a4c063816d049601fc02c80a70c3e1ba43148c6f194b016465380e50226049c68b4c6f8112092c02c80a70c3e1ba4314861b0df2195c1658c6f01763d7c6a181ef194a414c1024ca58c3e1ba4322861b0df2182c02c802d031a066c0ea81d309b60a5c7a48ca5069a33ba6a1c0592082350c6558127022d3d7e044861f0dd2191430d86f90cae092c02c8d3f03de35cc1048205031a074c14b8cb49ae7092c1344c6f81120024101820918de0f0466a4c6f8c361be432b824b1a7e07bc1344293849601fc0b68059014e187c37486450d2a0cdc1498d151fda35040f781d5001e0d02149c07f00b2029c30f86e90d2a0bc41498c6f0675354e044861b0df2182c02c8207033633a401b81f100da31be1a98d1685270bc402c80a70c3e1ba434a829298bf022403f8059014e031c004824d205e084c10182070412007c0c68c5f1a9e31bc6be4d4f878233f606e80c498df187437d85f70c361be430a807f00b233e463780371ebd317e03f8059014e187437d85f718be00dc67e8d1505e2353a67ec05909c207b47bc4c5f8c3a1bec2fb807f00b233f462f82f10066353a49ac24b00fe05b449a4caf818e04fc165856f0ac634dc6c8808918fe347c657836d055e330c14b8143147532be69b808918fe347c165905702da01fc0a28cc2914f0d4c6cc42998c3e1ba43228d37011231fc68f82cb20ae016445381ed031e074c14b8cc2827f05b403f8059078a354c818825d203e34a465782990d2a1ba430f813f014d354e00483c502da14fc68088e31a1634bc6908ca9024e07bc693c29703b132be0eb8caf1a51075e19b83a703ad340611e82471a19324e1e2816d00fe238c49acd0b028a32a2471c25919a90a661e2805905320bc41a0833b09b60d4c29d82591a5d) (ReplayFast.packedGroup 6 0x4182102c16300fe01642f580e7000640c482e80a70c3a1bec325862f1eb635a412e8063000201fc00485bd057e1dec0a3800b03f208341dc80c501ae31e2001c1630bd6000403f80590b7a137482b80a70c36187430f86f90df61ba432b862f0c961a74322833b000608146ae8d0f1b463c840f78d5f1fb60ddc26d82ed04db3bf46ad4205800207cc348905702c601fc2de82bf15ce051c00581f9041a3fd410290011a3d08160b1807f00020afc2de8aeb00b207bc7ed826d0915000e6b4816300fe016426e9057014e187c3748629194a0cec0b1807f00b2137482b80a70c361be432b85eb000216f40f786bf0112081426d8003124609b62de852f15ce0b3c13640038bd607bc03f8059014e186c37c860b0f6e36140018efd00da35ec1aa8d988d7f137449a8d36891b179482a42058112029c30d86f90cae12347bc8291031a3e94102820904cd0cee0b1807f00b2137482b80a70c3e1ba4322861d0df6192c317861b0df2182c2f5833706761afc15f8d0f1b4607bc2708fda8d7f158c2b584fb01ce000403f85bd15ce2bac3bd814715ca002c071852f03f2327c6ce8209041a014c63d85fd81ae025a19dc4dd20ae058c2f5807f00b20cec6878d251b4607bc04484e11ef2063410282091edd0cee26e816300fe016482b80a70c3e1ba434a85eb0bfa347c685833b0186354a2fec00109ba158c2b5833709f6058c03f805920ae029c30f86e90c8a186c37c86570bd607bc2fe80891ede09b41048fa5040a0a440c681d28bfb0cdc2de8d37200e138457282d517f113760b180e70bfa0ee407384dd1a6917f682685eb000201fc02c85bd014e187437d862f0c961afc68782bf0ef6051c00581f9041208341058c610bfa33a235fc61f0dd2191430d86f90cae01640f78f73052209b47d28d688bd7039c6a4437184ae3352002c1ef0e65000e03f8059014e187437d869d000200c4002800300660dc42f58c7b070e082404f45eb80fe0164053861f0dd2191400081ef1ee2074c1488fa489bb0024471433f9842368a073c001001216f413180e700c6093c19f83a509ba17d46d180dd018a1fc429987ec89bb093c19b8ced0a7e3ef219fc16301ce093c818806304c6000400485bd067e137417182910bd617d46d186bf01ba33b406280850fda141c82846bf801203740628085198917ae03f80590e3a1f9c12280a70c3e1ba431483b50bd5137619f80e7049e40c40318263000201fc00480590d2217d462e80a70c3e1ba431486bf09ba1b5445c46bf9b46037467686bf01891b562de86d4917316f469b8d250bca03743f880c48d230edc1dc871d0fce22e43f4869091730ed46ae47e98b7a0afc2f28aea8fcf0ee41da8d848e3b0ed469446d5857e1dec67e46bf8532357a26ec24f2062018c00080090b7a1a4436a84dd0d7e0afc573877b0a0e353c6be46bf80b222e2348c5bd1afe34c46cf8f21057e412c6c545eb9fca32d22f1c5eb03151426178837689bf05b40b78d6481cf00247cb80e6891b3f4405340e984823dca073c001001216f407380dd091a0e9429f902101d24162246c0e700fe01640b1853f20ae029c30f86e9196218a468842998b7a022481f87ec81d3368c68785bd0ad6158c19b84e109f61f9c3f48bf515ca03141268d2504de07d44c340e7800200242de856f0ac605b407383a501d2126429f849b05320e0479082af18fa3e942468fff052e2a242998a84891b019c36a8d990c4a235c37c8d1687030e9434842998b7a0e940048499000204f419b83af1f7a022c1c08ced1dea0f3c1268d6b20762aea074c3a50b7a14fc8248d9f075e0eac82d8c7081cf039c1db816d00fe016400480010a7e415c053861b0df218ec2de84990936019c2b78563055e1cdc7d2818a81cf000400485bd01ce14fc0748d191a3e179406e8aeb0fde1fc406282bf207103a60b6807f00b2039c29f9057014e188436f86bf000216f407483371e420a6424682bf15ce32ec575448d80ca002426f816d0002123214cc16d00fe0164053861d0df61a74325862f000216f414c87b701ba0afc0c98ccf06e21dec0fc83870122082404e8c7a81d3415c00080090b7a15ac2b184fb18e203a427087e715ca2fe415f85e509bf317c69840e98c3a1bec325862f02da000403f829901ba3262073c3b920ae039c1da84de81cf05b403f8059014e188436f86bf000215ac2b1833709f61c740b6807f00b2029c30f86e90c8a030c05b80010b7a039c2708ae517f20afc16a85e51a623f740ed40e782da01fc02c80a70c3a1bec34e864b0c5e00042de85b31b3e30c414c83b31b1e0afc6678ae715d6051c1b885030a12178c23a80e901ce3baa67cc089049a0312657c08b070131c62de8d7f1b0a179457587ef057e34a462fc24d0112080c616c27101891c7668c848d1a3d137e00085bd1afe344c6c285e515d60afc694902f19f207b449141959a16084c63040c798d2084c6924001819a00240008f8709be0004818833f018e06542de8d5d1a763c84129905d204230b226fc0010012031c03384df1f62037439b813906ca050c38e44df84c6031c19f8001049e17d400484dd032a408463840018b7a04f40338caf0a5a317c26f8c2105ba3c8480787370e6600040e68c7d1f5614c268bc63b0315000603f8059014e186c30f86f90dd2182c3148d7704ae)) (q (ReplayFast.packedGroup 6 0xee42de84990136052c15f80d7039a0654007818315620dac1e98aa4832b15bc2b1836d09c5003e0008c4303260afc02e816d00fe003a0a5cd011a420b9406881cd02862ac41b68c928137172c2e38231198a3ee415f809b05ca03447b38ab1041a0db40a3c14518b5023e02e80031a0205b403f819502960afc0a381cd05ca0344558836d014e188436f8681011e0b5a0a3c56f0ac635142238146829702342b785631a42052c09fc2af027d06562e585c70462331415f8fb90136111c67b8c74813716f40d7400f814e187437d864b03f208247b6400399ca003c05f80b3000215ac2b180030136312429f81971a4a081c0168194832f026c29f90211b46415c0078d0f1a0a357c0008c490006058405680b90a0e0d740cb805d0002312403f8c690196029c30e86fb0c9601dc0fd8047042233ca04dcd8f0a7e000c00780bf016615ac2b181d90426081c016819501350766007856f0ac60abc29f8003015a02e4102835d032e15bc2b182af198a0afc19b9066832b13dc77c40c78002315c7808c510fd23104109803a8137000401dc1531869000e03f800f01823f7c0ec8fbd0136357c6878da31aba341417884e11962039400185071a4a031c8178cf300760932001c5631a1e03040ec8da31aba13842b584fb0005026e2b1800f018207642b584fb0ade026c68a8d911fda0a6204dc00f018207642b1856b09f615bc1578da3013607cc19f819506df0a5c660433f9a3a3fe4136c5bd067d026e2b1856b09f6026c1368d1c867f28e40a18a8285330abc65b829714722a741678a4c84db0a5c14c82bf1951026e04d82bf0c6108160008c41057e0812126c0110bee1bec3498fc6801f003c044824d040e007c13680dd076a03120cac15303290cee15e85e11dd509b60078089049a081c00f890103af0374073c3b70189038e7f38092801f003c07380e319a1039e0b6816b1961003e7df80010a7e33940eb80e7001e312406c803180023124032835d00ee01140218c58801f15bc2b182af001e0afc0188d15196e364402e819301ca0a5c51f8a3b0a5e409c0ed40318ade158c157800f057e081406c803106760afc14b80a32079023e2238c91052e3462018c2bf0b7a1d8c3b28a3314760db4051850706de039468f8193028a046431586df0bfe193c00881f90062023c104809718f5039e0eb853f19ca158c2b584fb04da039c6af426d8ac614fc2b584fb03ae33942b782af057e09b468a8cb71b223fb414b8a3884db075c29f8ce50ade158c15782bf04da158c2b584fb05320cee68f83378a0e40f214cc297196a330c0518c2e84db28ec2838da2840b000461f8c39114e315a0ebc53f19ca15bc2b182af001e00046208d251a56342c6548d3700c2036414b83ab013605141ae80cb18c6065e0218076813734dc61385bd0ad6158c2d98d2909f6026c51c8a83153a2a6415e8449088a178428284fd1dd5039e6878d5d1b46138428380038006050c57e400f801e090c1208d0e801f003c69240e382e23282051c0a3198502966a08d210a0e352a004c297023100060048f7700023392051c5071951026e69b84e11a15003e1238d0a8003033400040039a1e368c2de856b0ac613ec6ae84e117e90006000800901ce000c1d280a5001e028c6d1809b013a0ebc7ff837118da07bc07140a399de003e00180e7000216f400780a3013a081400180a30b7a40846d18f21075e0e02051c00f00060e9400480a300c6094c12e83bf032e35741d38d5e832f0e9400483bf000216f415f8d8f15ce1dec1b380c507ae2b22051c1d7001e000c05180a500b2019c0cb82991a1e35740f78cb10e6e039418886250c561be436f860b0c8e01a47ed803909b609b214cc1d7001e00042de8205857e06be1728aa8832f075c0078003074e0dcc00183ad074e039c00082bf040a06bc0cb420583e6172c2de85c71b163e141188c75041a25520ebc003074a039c00481d704ba17d41df83a71a81075e0738d3b000207362b78563028f0abc245400f8006039c00085bd0ade158c007809d1b460ebc1d58c6d011231fc1c08f21055e357c09fc2e50cb502760e68d4a801f000c0738009000a3494007900b06c60ea409f8d30801f31bc0eb4005874a238a001c0e7000217ac001800f1b46026c19f809d000a038e02c80670b7a15ac2b188eb1246247c29781f50a0e3c7448e409d81ce000c007809b067e368c2f5800100fe04f400480590b7a15ac2b1809d06e2342c0f78923123e14bc48e84fb066e402c7dd80a70bf23dba04ec0090006030c16f400f99de000a005c25f05bd000e2f580e7000201fc02c85bd02c6000c818905d014e187437d862f0c961a74102833b0a12002c6d18d5d1e42357c14c850706ee0dd4007838703f608241068c6901ae0272005c69120ba058c03f85bd057e1dec0a3800b01c603940fc8209041a082c7fa8c8d09b9142619d820502c601fc02c85eb01ce000c818905d014e187437d869d0c361be430a80010b7a17f46d185091abe022c7c283b3190a31a22fec33b040a058c03f80590bd6039c001903120ba029c30f86e90d2a187437d864b0c5e00042de82bf15ce2bac3bd8147001a002c07181f90412083410584dd0a5e0d0226ecc9f18f6342402885fc8677000c8188d2502c617ac073905d00020cec245cfa50cb50cee818807f0522) (ReplayFast.packedGroup 6 0x117210fc5bd08ad084e032834a80eb018403a4099810a026204bc085012d08462c184d0841b160c26c42058b061352101c58309ad07fe2c2841883fb161420a41f98b0a10420f4c585082d01de030807683b316042d741cd8b0216b20a4c08702910536043814c835f16f422f403b86c600ea0cbc5950b5506560238f02831b018c0f4417b800231320a5c0011895051e0008c42828b000461e413f819e3fba08ac6590c9501ce24c83f308b900ee0018f8f00060b6c2b785630556000c12882df016602e4056803b0006094416f80ad017202cc0078073008601dc1e8809880e7000c12882df015a04fc139403b8426322c00c803b022a01ca01dc001007630ea09fc5cb0b8e08cc0238f23022b04bc62c411381c2047408840e780560cd2063c08702ee075a052c001188d000e00180a18ac615b47bb81770845000e0018ce4801300b419a40038b8a002400185c70a8a026c16e40098012000c12780630ac615b40078425076e03642e485c706ba01dc00a80430092353c1d1849307bd00c61a28424801f000462a40098002158c2b6800918920364018841e8013363c26f8003049e40c47df80a52086031c06c82730412045408980a101ce367c6988507057e00240fe800f052219340c48d391979039e12780630ac615b4223817b01ce1b541da8428822b0ea41d58d9e822740c482184df1f7e044c6cf8d310a0e0afc3c28f9903f9044e818904309be3efc223848b052205ec07387e9200a330a073c24f2062018c83686911171029e7cc81fe814b000c480809b8786094a001c00319c900160248ef6800700140018d3b1a1e08ec02e80011892036c052809b014d0276030809c814f03440b180011892358c65880e5024a044c31286f90cae09a40a982091eda31a2052c5630ada028e1ae8424813b011c03b409b8002312403081eb00ee011c6794009857e0cda002c005000634040b6807f0ade158c00480b3017e026c68a8d411b22017417280d1055e32dc8148297145a294c15f85331a56411c32e409b801202b405f80b30006001404d8203040e023c10f82090ade158c157848b088a1124680816d00fe16cc05182e501a240a41b680a50a0a13f40538c25194e0a5404e40a780ba1972052cd1f1a1201740f58f70814715bc2b182af1a1a30a46a59041013a40940518a3f0a5e045413640a38286122a04ec48b088a11242d9818d2051026e2b78563055e340404d848b02da01fc17280d120520db4051805b014e188436f8681013a141c0a28d0a813b05b468f8d37052e0b5a04dc0a5206640f2007c5bd15522ac422385071b3d002600180051a0205b403f80010b7a00246268d151a82364402e82e501a2003c044809b1b16414404683b70932051c31f86df0c423d44053409b9b2216f42f28b3b02862ad2007cd4105ca0004626806104c234ac0a582bf010a034c07381968013000c002800f01360274004813e831b141427e8a2d0676294a004c0891a0205b403f80010b7a0b9406880091a3e30fc7ff83b70932051c31f86df0c42029c02d8ca680130344172808902da01fc2de805d00120eac053861b0df218ec0c683b7028e12620c6c0d1075600040ca400980ba0344172808902da00042de8c57076e12640a3863d0dd218a466180e50011051e24d80d3008601840c5811b01320f3c03a413f9a020344816815318f60eac0a3409d8006001404e818d039a034c021813f02da01fc068805d1a020eac053861f0dd21a540d78061041a0eac02e8fcd1afd04fe2b785631b3e111c09f418d800216f462b8f01091a314204ec1af20d5026e68080011886343404e80610136010c069820d05b9026e63280cb028a32aa047c0890b96171c7ce8202801f000c0028261001e023c0c680610136021406980e68137000c00285cb001e171c1188cc503f2000c680809a831b000462b8c410a0e0afc149400f8ade158c052903309c50016001800f01120964103819b031a007c00c856b0ac6001405680c10a7604541088001187e03447fb805d05ca3c6a08ac4db031a007c00c8d0102da00042b5856318863434655904100ba03940ed84f90c920d7436080750c5a046c08a40058b8e172c04482590406081c0cd8235003e08240028d0102da01fc10281d9000230fc0688ff700ba0b947b842058002310c0ecc0d32025003e6c7800f018202fc29d80ad0172000c2b7856b0ac60abc0ec8d35057e0814021821189f208361ae8076840b000461f8c4318720b9414b8a2c83b3172c001856f0ac6003c06080bf0a760abc24584db1a0205b403f85c7046234d415f8fb903b207e667b8c6083b301740c981d906de076a0ecc19300ba192432286c10dd2188c32681ff06da3dfa047c08f039b34640d7c4470399003e001800f1a560afc0008c4d00c235042de82e50296034c0218197078a12641ec8076832f16f45548ab50b9217146c5848509522aaa0a5cd2b1a82172c2e38d22801f0ee40018d0102da01fc00085bd001e30fc6858d0d00c2036c15f82e501a21dc45588aa906d60db42238aa5014e346430d84990df2126c1e7863b031605440a9811b190631840258074801f000c1dc8d010b7a023c24c809b01ae052c15f800f032e010c0e6806105ca2ac41b58aa5079e01da0cbc0010b7a03441728ab115520db40cac1451871003e001808f1a02)))) (q (q (q (ReplayFast.packedGroup 6 0xa2a628c277051531362cd8030989715e416a85b08cc7198c19b4c498dda198419b4c47895e131a617cc2f02a630bc042808902a237aa350c46b0af210b41bf837508261a823e8c5190fa1310e1f184069877022c0438479187531062038c3f851630f622386b098770fb41264c398906113261ac651046519e61e1867898630ddc1c184c4985f021404480871bf605647124c2d896a15da614c233184f005401281c892ab16ec1be41a98b7606a248ec91d1ced24d60428087126a255257ec58d15f9309633a866c98432b9c14e4987888e261a5facdfd02b2389a57ec29d0b462b9e30386f695cb008c00a810c957709e47874a85890a1132526c08b010e28e61f9824c8c3300cc03586190b5128ce0a98e12930f1bdc28449559c5205646ff493582a2054c6f7491d82a6383a480c2550342078a471c24f11ad06a628c81f51e9a3fec16041a7834e06a42bb48d78332078a45cc47b0d39229e0ba8148900f163c26c48058e161baa3f6cee70a111fa625784ca8fcf165c3dbc2b303991e1603284268f07022412b80c48ee30cfc306476380b63e4a3adc055005d1cde25d859d0aed045611c8267022a3da2381c3bb0e051cce0b28fd3022d1a2679586888e3b0b542d38edd1e710b8e12882e28e1b12b42634709882e1c52383c47d0bbd1c1623e81f8821f03ac0a44109821e005c08446fb87da19c2349c693100a17bc37d470385fe084a380c48d0dad1bfe2f785de8df71a4c26a88048df311e41f682688d1f145434745538d0a1b24262855308091bc6238830f07211ba61f681e88dcf0b3c16246e3864e07a2370c59f08511b7e19086d987d607f236ac27705a20a72287c3770786143a17dc571052a084402a82fb065d1b4e23e86cd87d609a2349c8070b12142437686750d251b2e19382028d8f19dc362cf2b0df91b062cf82a88d7f120c13046bb8b3e108a357c4b9005d1a96242844e8d4716242d146a188a6101c2a585a28d3f12e425b802e8d3b0fcc130469380fe0204349469b84de30b2334c4650cd11a66080815e8d2b3d3413c8ffb058d1a4e3c1875b0d2309e4163468f81060204337468d9856168a345c6810d711a0e33b868188a6168a33ec3b707ba0312337c4af0a1d19a61f184508cbb020c1d584588cb7005c0e1465988f6093232bc04f0131195602881c88ca3160c0e4403d871200f4071464f80860262325c01d029d192624a83f3043d191e29583a28c8b0fcc23b848f043d190e7f0862c89df13ac2778576860712fc2bb430186060c042bb40a78102090c15f80a68c830a5c07080e91f1a044231fc2fd065d18ee1da82128c730fac0fc46378b560aea0e9c18f0ece190c0e946358cc60a32318cf3b05cd180e06c80450c0518be23183748a83150c2a085de8c57030c1ef41d784a205e40eb445b82f218920dec19103f6116c0de462987d619c2312c25f1e15188e13c82c08c431204134461f8512198434382e68c3b067c0e4461b9e260dba09fc60b027d185617b832e8397072c304c02d0661180e0978fa08bff007c0e145fd833e072a2fdc2f7042517b60b585ec8bf305ac0729002845f12b4774422b845e176c11545f79e22132a2fac2f706650bf617e82fb0aed0cee7c4833a8bdb182c640900288b7116c32645eb82460cea156c59f055d0a9e1538569055917a634c833c8233039408c416f82de3e52071c07d01c5179e02e8f788bcb16d430444218842108a2f0c0811f6d170e11e901c80bf017c80445b38b6a3faa2d8c5b51dbd16be2c08f168b5b014478f411382ca044a188c165062114c60b285308b5301f46c145a58b763ff22cac5bb2031156602881c28a6716d479e406d80b201b2034c05900d101ae02c806a80df016403745118b6e1442287c5b70a1d14362db850c8a1716dc285444f8b72113a225c5b9089513262bd84c8899715ec26541d380ba074a049c07d012507ee04081fa867b017c19e434180be0d020edc05d03b5075602e81d48233016c08c411780b6045a088c05b02210a362bf828c851715fc145428f8afe0a3a205c57d081510262be8408880f15f420342898afe0a22284c5790b49138e2da85e6858316ec16044518b721142226c5b90899137e2dc8ee0858f16ec16342c58b760b12161c5bb058513762bc85a8880b15f420244d98b6a17a226bc5b50bd913362bd84cc898b15ec26244c78af6131a26ac5811e19134e37886e689a31bc4337448d8de21b2a1bec70106f90bd638082f489171c0434f445f8e02194222ec7010c690d2e374834a88b71ba432044598df23d2a22bc68d0d151126346867c888f1a3433444458d1a195220cc68d0c71105e36386c4882b1b1c35d44138d8e1aba208c6c70d450fa6363863687871b8436c43bf8dc21b4a1d6c6e10d410e96370869a87071b8436643738e1a0dca1b8c68306e10cfe37d833e87031c242e1437f8e0e170a1bec6ff0b850dde38285c286eb1c0c2e143738dc615621b8c6a507d10bd634782f48023180c008436f8bfe00421a5c5fb00210cfe2fb801081d30174074433b81ca016c7d443378afe408a16ec5810b610b5e2c08f068533022c1be409f810a027a14ac58309a5078603181e08527022c1bf426d81160e0a0f2c06303c9078e03181e283cf018c0f342078112081a134c585082509862de845884a716f422d424d8b7a) (ReplayFast.packedGroup 6 0x2f60328427017a02e437c8498801b0004685812101ee01940308133084e052c247800d00ae192c09f414b8e4a334421b872a827f018467640ab81a21d8a04bc16501c2400a02bc0ab00260e7404c40358172019400e803502ca058c0a48e52806b1d54000860d006a025c02b806502b2386202bc0bd01560d3465883df00ca0e5c1cf8d8100ca01840a585df0a8214f476682490252033403280571d8e3aa432e813e812f01940318e98806b025c000806500c600d40ac8e06806b025c3aa8001006a01940f781ed0bfe3aa41118e8e8bff01942ff87691d1500d609480cd006a0194034860b190205646fa80e10621025e05e80ab069a18341ef875500020e741cb80968bff004c2ff4769817602ac139460d8eaa000405c8065003a18340a48d148c1b054405c80ab003a004c04c839d072e1834322814e8c1b019474083551d09025e0558013012e054409480cd006a02e4032806300ae0074110822902923a0c7328e6f1d0239ac72982ed0ece03843b4860c8eab1d5400047698102064c19f475580ca01846ef8755085601840328dbf024203dc05c801d026605443928dc51a72109a3aac06100ca03dc05c801d0eaa05440a78dc48eab019437c8427091e33443ea84370fb91cee2b881e88cab12040ff455980ca018c2cd84f8852f0a5c29843518b3610a2123c6f309b9038e12480e283ab07d476b41d3888e0a3a000c00102f7120c3c240218a123d14145400786a20d4c762400199de1d54003817b0ab20d341a883530042091c2f980011d8a34242ef8063003e074c7488e9d1cc600dc0f680cd024601a43058fa30a7e3b5427081d4804300842528ec28ab3001c0bd835300c63a747318eab019a048c0b2853103de08ec69382911ec63af21cdc51d03760a3c62b84cc848f0e6c6b7417b80ca05ec76541d3844615620bdc00706aa1d54677817b094a17cc000834d015601940098e611d823604066812302ca074c68485df0caa026470c82471ec63aea123c0651cc2059409180cd00c63a6412382971a4e1da429881ed1d52024474782230e7519560328e6100c63a647b18ebb048e349c0f686551d1d074e0328e61024603340318e99052214c4754829100ca36040318e99000202ec05582730a7e15041118ecd1d1e09240f681d282f717cc1a680651d920d5475f817b09510d06402873480430084009840f08fe0cba003c75519de1e1469a800700c234fc6d6400780c601846e68d4100ca01840068de100fa018402b8dc3024a059406583410a7e37a412483af09c2001a1a0c0610196370c09280b9003a3744247814f1dea34da006c06500c237841a78ddc800f1d8c003800d068135060308d3f1b56018405c810f02a6371a69fc0ab002602622f3c1eb0bcd34ee1f587048cab0074009801f0caa0c9c0864d39891e053a69bc06300c2370c6e68de51b9208ec0b28083074e3e5269ac3d30ea9345e4c38c508737008400985850b060cca0bdc02100260e6c207832e807700ec0bd4c4388ca310a62fcc5f0df91d563aa8d1719dd1df6167877c9a1b120431c476d8a9a0a2a3aacd0d19a21fd466287550ff6167c39a876d1a431bb468ec66118a133be68e8d2119a201846db8d0d19de01840994cef80c234d41a78db319de1c9421e87f499df01841a680210026123c369832f073a192c6774d3580c236d2003c6971fc63c4c7e280072005343624d8d0c9a5712bc28a84c69a1b34346954d31896a0a52695ccd11a5534be2b88565084934ae6918061086e379a694c65d0c1534961238d269a1f166c6624d0d9a1e334468684371a47061c3d74d0f86a20d4c7628353069a02f405583df073a387406483951d9e0e9c04180631d3a3b4c73180570246343c75e8cc10b3e3d8a690c3531c9d347e330828e9a3b01947254d1989021b3268bc01d0026043268ac15902a23802689c3eb0dc712043714d118b12138a687c297048e1cca686c0651d95342e0308de69a13008400985230a420cc2682c2cf1e8d340600e8013020d192e05c864a99fb1bb467bc661051133ce0dc833698c7318c26e4cef9b4a054c6d74ced82b205446d44ce98a42084265dc0611975339623185e48c3f09dc30f4cd598ae0a22660c0bd01720194660849899a3165c2d54ccf8b2e33160328cc387d61092660c3f3084932f66ea81251b7532ee65a8db100c232de08e8dba996b048c0948e20996302f4055852307bd32ae16885330ea30b9c22b87168e331d4438c4c3d987a1bf2654c06500c6329e25a84f8986b175c61a4ca59df232862cf83008bcf08ec2f341d5831e09240ea4c9f8346078208cc16b0231192600c810686f311ec1bc86489933034c03b4c9386ee0f0c285489d992603ec080889c992720f407e8a008e331c8c08087188ea303f407d87509923018c0f180250189323637686c90989322e1f58c858b3e15da641c30d18ff12bc2624c418a9615346204c7d896a084263dc315064a00ba073c01701cd31e628e81b504ca085263ac04f013d198e2bf866298e312d41a284f898df15e421b846f0d1931b601281e098d3104c20247d18a3e1f42632ce2702a637b2631c6ed0cc21bf2630c28b18bf111c37b85a28e87145c3a147cb88ea11a43e54c5d810a00540448025039208ca62dc085011208c41158529184d31662638c578706199262ac27701f6)) (q (ReplayFast.packedGroup 6 0x360e2938d829f7316d42dc8bfc9f6f06cc74e4fb385f209b27d8c5890b1a2a7a6a2cd450a8e15446304cf79dd21bb42aa8cf69f5b153466a4fab859618127d4c0f70d993e96290820c918306ec0dc88c09f47093c2a24fa18b3a12f42bb4f9d890207e27cac1bb0372230a7c9cc11030e2d4a7c5c46f08d22faa7c4c46f08d228226a2c5791a893e162bc868c9ed73cac246828d1ed6132a7c0c47907da07e437c8f7f85f23df602983309bc303dc6284d459bc20dd42a68d449ef30fb423c81f89eef148463e4f7383560a525dcc5890b162ee27b8c4b9037e0a527b6c1b312493bae28a8eea9ed70c1c07b81e89ed311bc50d44a188ea11bc5d5449d89420b442d386eb093a3b6c2994f6388de3d8a7b3c0f70df13d167a28c509ecb11bc23a8b1a9ec711d45d24f5f88de11d45d64f5b88de11d44f84f5188ea27ca7a5c47907da3d2602a805103d13d1607b82689e7b3b144ee41218a42048279dcbc708ce2e62797c5170a2a2e42791c46908de2f02302c6050a113c7628b8f1c9e3f0b4430f47ed8a2a1fb463f4f1d8a163df47834c698a3a0df2367cc690d9d22fe0dd81b9117d3c6e7888c7e8d4304043504f03888e3c0a78bc42b061a1012786c46508e22e8a785c05506653c1e297858f09c53c0e2a682889e033b045a3415782ae0e4277bc42d15153bae28c89629d1f11cc7474ee781fa211261fcc3f081523160dc88c49dc309dc2c983729dbf145428c89428d5f083414a832b0d5d3b562378bca9da708540ac828e9d9f061c4bf4ecd88de2c9a765cbd1030e2cc2764c197142d3b160c38a1c985b167c6164ec381c202aa67eccfd0b4d3b060c38c009d7f15342844ebd8b360d1420f49d793ae277275dc58b0a113aae0c38bd09d5306ec74ec2770511074e0e983809d330ddc1e1850a9d2306ac6984e8f9cd630124bcc51512f13a2e4ed8e85830e286a090c02d00360482285c4b10a5e142a741c5190a2e24f24cac0dd04e525ee4ca851d0a3625ea4cac9950a3e2eba4bcc5190a2e25e2740c5f3095139be048837f08220e42090c30505f20482735c42d1bc92e3e239846f08ea2e3a732c04d01312e5e23a8b969cc711d458b4e6188ea2e52707c2771c1d394e13185449c9f06e44814e4b84c608b2714c42d080d38960268cb093af14bc4eb4e218a5e368a70ec5170a2a2e9270cc5170a2a2ec26dbc1ab011a08ca620c101188236da707c1ab0511381e58f818717513806521818714d137fe5908187175537d609e869c9bdf0ecc6c882929bdb27c46f5c187139937a61d982929bcf146c01a4d099a1210226f2c101080d37862bf868c880f310420343bb85fe0eec1494ddf8a2a0df26eeca7105a22f1a6eac5b7095e14546e8cf11098d33f613b8cfc992716dc25785151925372625a8dc58b3615da6e1c277147536f624083eb1b7936de6be85a2879312046db438587920e126dfc54b1e7136f61ca81f88d0319dc2c486809b7715e42bd8a2098072d240c38c029b6f0c9c0fc4db380021efa3c8c0010f2136b600087bc9b53036c03b4da781ee1bf26d2c3f5005d19be28a866e9b47164416884d89b3f16ec55dc57f1575367616787351e5e188a6ccc6fd1e8a1cd26cac3851b230c1417c82109a9335243884d8f87ee00ba6c5c42d08622de26c4c5710aca107a6c2cf3709b1360e18f8c7c880f168c37686610d0a101a6bfccfd09b934fe2da8d3e8edb0df41ba86ed1e561db42844d7d9a3e1bb26bdc3f70aed35de1fb86e081eb0fdc07a4d73890a0d026b7c055039135b60c38bcc8d17162434546ff8b021bfa6b5c01b039135a64ea8d65830e285250cc1871431358e34881a5066d201640285a29abf12c429785109abb0b3c57c4d5b817600ba6a9c4470515348669085a69a9f0cac6a5c1c10405352622987349a8b3cac1454d438af215f45024d419e56314269fc37d1a731bb439a4d3782020a2a399c05b0e651d3e000874e9a6b10ac2168b829a4f16247744d158dda168a685c101051d143e2bd85b70a2a143a203c4071a13155c14546958b761a52287c4af0a1d33be2da85890d1930ae61584dc99db276428a89d499cf0ad46a84cd9885610b44f44cd78b6a332e2db8a288e3b10b4217884282db164438e40a782da029a61ac5d3186933261f986ba8c8305c4320464f8a2a193a069c08501a5320e28a8c829917161464546a588c61a922f0c2430bc1170e06885c280bf091402f45b18af216c205ec6d30179331e16885329963035c04c411380b6044a2d4c0c90b511fa603f85bd010633647908cd7010233248188cc71996339c2b585630fd11d0e28f87429933010c64c4c8d80fe020434847e989c213ec34947dd833207823eac3ed0e09079e12781e68ed300a400b81c883cb06640f24755878a1c960bc84988cbb0144086464f861e1fa2325c9e502022d92312c59f0555034e03080d30c491836069864e8bff0fb413045e782ee043a2a0c4bd005d14f60d38206873f149413943538036041a1a7c59b09e9015e28d84c4806b162c2568c8d0a11001e25685090dda1b2437285bf098900060008035000e015c1a98e6280af01846e0834f1b7a015c0ac8da6849311941f18404831f138c76e85a28297063c2f3413f81ee1b4a055c165015504860e18202801b05640a88e02800f00d400683530002001c02b81591c39) (ReplayFast.packedGroup 6 0x1df2170cf370df905ee0bd87ab19a202ec05c859f0ede204c17082d10f6b0ad475747ab8b2e1eba3d4c2cd216905ee0bd85870b461bac76d859b21721ea43da8f070f5542e60c3877ca16f040462847279bce1c9a85ac279058542ce13f829aa16304f42ca47fb864233a23fac5730aca0aaa3b8c77100d91df63be8cd10fe91e8613f82cd05351df63fd878509060d043be87a0a15f14841908c7ca15b13c48074097823a025a791c4731e45353e2958d4e98ff145463f46cb8a4e1b2a069c17901a532d623b8cb49ee314a47b850878b6a421a6ddc57f1b7542ae2cc85f103991bbe2bc86ee800f15ec003416f80fe05ba634c57b18d11c2625187091e7142a62338374a14f040437e4d8b80a60cba692c48f1b162d9c21b8bcc83db371c7338e7f1cda39540f68d248747021404583a2a14b021c045824ca14740e46bd50a18d7615d4360434f869214dc1a7509f864e084284ec4b7063608426adc0b51ab5426e2b985650551426624184a8908f0b3c423509782f20b7a84ac2f720713f7e2ce84f89fa73f4c7ef509384da000a832d06516a54246103862b815e18aa847ccaf0005401e2cf90069b0b27fc1248a08846b08cc11a826f040d32de1678d85066d32d6247869c8acf32d465b8db0828f159c0a3508d84f241ea845c13f0df9418e0d99062a113123c25450878b7616dc58150858a3e146456750838a9a3ce2840c51f0a322c7a311c1f30c4541fe1678fd8a0fb17442a250758b7a41d283dc2cf058541e60a38567000541de16689b4a0eb40e4642c3f31909094e039825282430484149500b85723aba056c0ad201541ce02a82108cb700a432d5059a0b22af42188ad6a0b310b482c440597c6304460f8b8d177e10145ff507184ae081a611cc23000541be28b8f0e9fa73f4c21b905c9a8715fc6a1506d99821e12835c25b03c541a61728e72a0cf0f0410946d58b221b52832cb05059a2a82831cfd90d120cda830c579110e146469f505f81ca02aa761c08307563b0a82eca5714b610b453043b987721512610c58918421a8a823c59d207215da21cd0470871416e1678a2ea0b310dc55c5057965e0b3c56e4d7b8b3e35ea346c579153a1a3281cc28320ad0f7e03180bb20710ee61dc83dea0af0a1401743b7876e0f7a753cea71bb207bc74b500f84ba078a441c883110210ec5b14883886a10b444148898b12403a0c7c589031d10e655982d514a110be217888908722f3a82ac5171635275e4eb89d8880b145c2024ea59bae3a940f78e94a0a331ec827c59f07ee0a142bb4fe3a0a2413c7f150538d76109c1fa82128eab1d5415646958afe1a527efcfdf14f528c62168a309faf3f5c5898b2f08562d0a7ebcfd7086210b45865051971a2f8c2158c10a09f10c42168b7ca08b368c82284d8a09b0b3c160504b859a21b2824caa705aa2912823c2d1208b0b3c51e5043967212145a1504181da03bc2bb503f84f209dc51a4c4998921cd280cd0191b4540f60e88f26a07724a40e88c08a07302e416f82a69e77124c214461f859a187a786cd491a2125ae7868f3a904f25ac2188435104d25ae4b5843d1055221e81c8431086a221a81ccb67087a228281bc30d1e3540d62cd84f6a06727ec2338a12a05f120c663502d8b3a13da815c5b50b6e2f82814c2d105cd4016183803487ab40147a643c787aa0f1c062502784ee40941344ee38b6e119c771502581ee3c3a7d6cfad098d408e2cd85770a8312ec2a041cb80aa072a810c5570899132e28e84ca900b16244024247848e131a265c57b03760dd42468f2b051e0a2407b8555099607a280fc0550bf9407628e8515133d091e1c182468cdf3dec1b1866ea037401432f48c5837623144a444df8a96137a265c3070995406679b8e9c8dff148c37f4c478372311a0e6c2b103993c6e2db8f1a903306d440c4c479d3a315c62349898b7216dc4c44cd599aa311a80bc5b90b6e2fba809c1d109cd25ee1838638871f0dac1c7497992f225ea6eac57b1ba9193e2db857d1e22193a808c423084a0f0424c500f8b463b7426c443988722da2805c0c107bd33be2bc8ceea0130ef4657500787ea15da802c6b5089940060d989229fff31ec10841d9856207627a9c0551ea60cba7fec46d08d627b27fcc5b50b6e307a7fbc37d0e1e135a7fac3bd05253fbe2db837c9f9b12d47e64fed869e3fae12e81e09fcf09dc7874205896a08127e6c345069d3a462908d308d5b148414a440587c60dac2158309080a0e3c1d686ac9d071484748497592ea147c28b898292eb2e5428c8974928b3a0c7e689449fcb0f8c26f4c2d8b0630b27dcc5b71f712a161f18a8492ef3f9428b851912ed3f965d4851f131d10be2178888886710b42188435110510be217843316f53f8e5e8843716d53f865e8843b11493f7e548842b14c13f7613b858d05353f6e235846517d53f5e7eb8b269fb309941734cd999b227a450d842b140933667ec8cd9086e27827ecc9e3086227fa7ebc43716113f4e539843114b5222645788890856228a38fc0010e3d3f462318bc4953b16242c6858b15393f3e2dc85b7141d30ae2bc8c2a9f9b147c4fb4f0f8afe3c3a7e4c5b90b6e2cda1c2c38507453b8e7a686b51dc53f1e17c82929f833cdc1454fbf8b1231827decfbd0a2e14644be4fbd933e147c5dd47518ea213627ddc1b30511))) (q (q (ReplayFast.packedGroup 6 0x17e0b085d719fe08cc09681a100d60a443058c81022e328a00fc01f11c6340a00fc009192a14fc1378d0319be085c61a805f01c6007c009865080bf18ec6ba83ff1b42346c6998d8105220bac1d7805f09c217a2071c53f0012340c10b826f19be30d402c820907a20f2c149833b02c235d46d08c771b1a346c01c83890756038a004c58301ce00246b78d028013160c2c2801900110cee2c185d704e2149434d8cf9010a30a2073c52507a20e7478582171a05028e2c187691a0616142c180a301ce005c01583d10665028e05180cd1aea16042f682b505220aec08d910f01d6028c2f585810bda0ad414882bb0236443c07580a319ba325465c833b1cb517ae1aa8e5b0c16320465f85eb19c517b688785850bda046c08445ed8146443c2c1876919e203ac66680cd195a037c2f68c951cb5443e8878d9299cf1604673510f8146019c00381332213160415d8c86814709c4629801700ee156c2af80a2988b160415a8c44992b32548764f0b8b06175c2c28233186a3c2a879c2bb0d81325664a834d0bae09bc2928d7521e6442400c8055040e08ca64acc9506aa364a64acc9518a544362c082bb18890e5e1cb83ba87ff16041ff4c35805a006c61a40938196024a64ac34d04e201dc022910c98e731cc0ac8c94a21b326c885c0071b25442602790f29093046c08482bb0252321a22ac17708aa3dd2423c84710913b9e0808ee6a20f0b3c1688a348e130b5438442538932094c062510581e2052282dc2d120b5440e53e8adf059a2cc2880c8cb117e23fa87fc9e30dfa2af20e6c5990399036606c90e7809201da771c5171dc537161f58dc49be3040487343a38a4e0e8a3ebc00d1be11f26239847508de1f241e987d68f9711bc23487cb07a61f921d1c481064e0e8a87cc3210c71094e2de80b70166022c0438252992715ec64950ef859e3d3a08fc11f1c793cb62e884d49afb173c79641af87e606ba357c5270d5d1cee0dc8d7d0e691b2e24083270e761b2a6a9c5b70a2e11d41be4c478a2a311a368cc7f0fda1b442a68d52a18311bc2398ad6a16700ac1fc86592182087a856c5c121bd3db6234847315a9352e234846f15c134562378bec99ef11bc2348b32918314a41968d4a81ab08cc06a8098913f12e40df86ca84fb09f407c828a910311bc1be481d903a281241bc1992159207618789f88e3b146c67b441f8b1a261c74e43ff856a35521b8c8d3142a06d44a042bd91823db44c6412b8aaa0a22003c00701ee04cc2ad855f084a0d7464c812a845f0564633412b82b231da003c12b000e16042c288a30202210a003c5830b02161411788370e3a20f441d840307fe10042188833108a0dc42c48483091e20e4877883f0e6a0d0400386ed0d6e20bc15e844c845f107c0808585103a06e42ea90b3060e08bc44f90ef110210dc1858d1507a62232117c585045e145445050b38b0a22942c487ed1141107e2c1858511390dc62ad855f21f2107a177c51d216500461778371002143f60808b62a1f7035c1ce8656a1f30d646ba50f7892612a278dc5151e3543d60808bce9a6b2dd469a8b64a1e7160c2c285f4a1e30d7464c50ef8ab6157c01850ed8abe156c21250eb8b3a0aba874c5910b6a0b547a75013837231222c9c5932025392e1668ed705ce07cc72550e788e63c3a872c5bb1de5438e32c90db8bce087a859c1bb19ed3456859843121b5154e2a98d148c130064304409f8096027a867d0cf0d9943861a284f4a1bf06e467b50dd8a520a5286dc1f91135428e851802ea16710c41f5889a95cf0b542c690b315ce1cd2859c1d1216509ee13d828a9b9b07ac6e64267806e07c413350d987d606262cf8424814f0afc1d58507014e2ac40c48868a1af308c17c8002a1ab0fac35d50d38b121fb2868c6d308fa433e02981f8a19b0b5413f82c0a197149c10650c981d603bc1304c6d82b231b212cc259040d3b462c981d10f41137e2428edb0d6a137c2714ec78616015a2bec57d08e60df274dce9b1d8e13847684dfd803601da6f8cdf102a638aa636c1511bf9230e49688d90376230a4a7c1b3036a288249cc939135e06cc4a74939837206d449c406998da031201bc03700d1396e01b806a997b32f409681231cb5431e01481069b73009c198460fa082041a133c60f04cd0e9e6dc8dc70246395219ec4b51df901a60f8806885e30bc41d3833ca18b00cc0354db9825a04946dc4fc787663f1a2f1c0170bc5430e13f82c2a18305dc0a44dfb8c02170a105c08100fe37ea08ac191041604522f1c02b066104460b285e30221095602381c90386078629482108343068412a81e0a00701140854fad86ba01da14fc29f168a060443f429f830e05fc458405d80b6017414f461b853e400c02d861a99ef33dc2a48fac99ef33dc284422f8b1608ba85fc10108e6101a2f8c33712a513e62f884d4897712ec1a384f8860b15c4130824d060a3fd2801c29b053e05c48014713877e1c4a85ec3f7084942ee234837ca17315e423a8d3e9f7f3fec1614f339e66113270cc4e11d65348e70c8c150a362eea1b7c2ed00820dba68ec08904aa031214cc0d707660e5c04c801b053117fe23c85fe90271b1c16147ab88d638a23b7cf471a3a1c3a0bdc2791f7d02f62cb877d02f61dbc21d842d003a004c2cf87ab020e02f439147ab80c20ad409c476f9a46) (ReplayFast.packedGroup 6 0x145466a47b78bde1eda327c51b0c9d31062398c40990b16f46424a8588ca2a12666c2831f4128a62398e6a944f15e42bf8a1080a301447a04a19820e04240298f78941f0bdc7da487b8302061c43d49d9860e03dc0fe455388da0c3c2168552849327641248a1891c7078c47184b90529280e237837493ef041419181fc87ab11a40a183d4938b15e469f4249849227124f3c57b095a146c7888ec6938b13e451342498492271223fc3bb084d09261ec89e708fa11fc23b8a0313ee283c21883090492104c37a86a3145132fe09e8cb48e0f161438349c59d020f4c4fb84f9144e120c2478a0f1452119c4e2814318660b3c4ec4cb9864e3dda2fecf4b0bf932b677d81329947050c5ff4c958b361092648c5150a3a2592329c1011661085604884750ca6085212cc2590455323e18f8ce88a7f020480642a987661912146c279051907662cc81d884b70aa4155825b0a7d12ee25684ba990f1634627c579189d32060dc8c778afe0ddc1c08383088e04ac2634c738e1e198433a86fd02a241ea636c4d5056931ae0008db30b621f02633c123024a36aa632c573050a0a0c63d8ce88c930d4c25f8f290c91311628a9036986f0c7c8654c358b163fca619cf470e1e19d435b902105850a5e7238e3b1c4636d414b8e328cf305240a68177043d0afe16682d51629045606882e5057e04522a7c3750a9e1312077c0ef1b490ed624883b5084d14362868679058130a610884b707092bae28d8517182d2b9686d8a38946f012c6584a3180960262453c43915411fbe0dc87ef051d220e2168f8490ff011c03c48498b763e123f8c5230be63b92383c5f30e0d19962bf8ef289770c3c02b43c38a9e3ba2152c2a50b1215342a48bed07862fcc509892303720a2433283830992131c25d851b16e60f445d147ef98ae132229bc1b9124512ee18684bb110513c62e885dd21ed0f0e42485890a6e1634544858b17f212d42c187f10fde161c27a834907863adc2788f76878716242c58bf9068a2dcc1a483470fe2163454487ef0b0e10c41e18bc700aa13c41f590391aae1162424c5890b163a445fc45378b12162c5fc84b520690f0e21883c309770fac5e343c3886221fa152c58917da1624509852d0b162fe429b8bfd114e3a447bb8055035612d42c187f10b1a2a243f7854d0b0e152415283d9051219941e184f1097640e4424802f037e262c28c850d03ea2baa424cd7b21d63d5c00744f1854207747e190d714610a962c4858b17f22ff44538e911eee015425a85830fe2163454487ef0b0e355c42481dd09e20a94518cd7b07950a962ba8285054a3cec575825902923ac475082bf1cf921262c487f10b162fe42c68a890fde161c25d90391091229e2c48a1317e6162449185150a9a06e466a4883860e0c3443fc705178d21262c4858d0c4a2a221a9c02b06a5211e07e80fb13f91d6e1f583c8881711cc0808c3d08151b1e28f8e6e8cab0c7432a46bf8a52080a328c0f718bd186679b85328c171afc40246039c1e3a422f6c47308de2f3a2f5cfdb1fa22f3a10dc0bd20d9085e10b821b05a20b5442d45e99bf6184a2aec065018a009c109453f8346078a219c0db086513ce1278c9081eb0a1407a445989da13cc2bb4037819e00da219c35d1bfa3be20edc1db1f1a0462217cb89181a10ac5ef43ff8102090c7e243cb85fa1d6a1d9c3951f8d0ebe36390b4872f3f643448fba871310bc4418433087a10dc44d433b967a10b459442eb98da3192174cd5d1691092e59482cf15b108be54b8b4b059a2bea112c22514960b54556422585a20b3c51b421b842e412c43f4217908e21620ebc43920c9068621c81a1059e441c1688a30834341242168a4905aa2aaa0b0cb31168a10b45a9412d87e6108a089c0092029039e216810113a5031e597810113b5028e77388a4803f40e436040098012028c2c2801f052231140228581003e0a4415a8c87000e339a00fc0a3003e039c08985852006031a089c01f01ce028c2c28135008b011408640e7801204e4886401f803e0024629401f8c06326c3018581003e0ad41518209000e32e46398d6100b60384089821b044a32643138d2d19fe3fa40408191048607ec01f833f05d214fc1e88de91b2e141c6c340c78b020aec063401fa1da007c004855b0ac216042c280e7056a0abc0968c3302b230dc57280650abe075c35d412d8ab61574138853f076a0d7427b80770036084a073c0090ab6158413882ab188a319c0ac8c87008a3eb200fd0ed001243c462940098b02355415d800900ce028c2c2801f0265031e88480071aa101ae17c806a801316042c288490b02161400482bb045e04248844009992a14942eb8009035608cc051858504e209bc10480e7021a004c0298c7701921864862860b018e229c0a98ce2818f032403e80590a7e031c1c48d8d1b42359c1d981530496059c67c8ce308b205dc1d88d9a818f01f46ac8d7902ce092c0a9845919a60ec40638d7081cf019c09940e381921862035c2931fea09b4060814904c10026066800880bf014c086401f80960432004c009192a14fc2ae855b04de149400f84f709ea018c1da833b00be33d466f81990ca231ac0288159191d017e0b080590072017c10d822519d6341c67f8245072e04b467d8d2900d5017e01c80670b02017c0cc865100a204cc15d822f2211)) (q (ReplayFast.packedGroup 6 0xf5c29c82529a0f3d8416f4cfd892e167c1f985d70b9617442ed91050602419c47884ef1f1e1512676c59f07761092639ccd10575317e5e485151799310634d8544845f08bc5114bb5965614bc5964b51943a42fc5e84b23975a28a45cc4a6f99920892340c681211923c62eb85cb08b20aba125c24b17ad23be32986a3018d190e477851511e1182e2c882d50bba20142d184830dda1a7433a90b08acf2b7c5148b048817040407d8860844b07a403585dd0ba2159c112860b0816061c8448aca881717742058cd107a2206c13b881f1a6e111c32186f7160a3f8c2d3481f830e2b5a40dc187137d1ed65a882488c1717742e08aa5154e26dc205810119a20f445598fd7080d08962b382250bba0b6c0f4806b0bb6182c3da82d51036102c66883d1103d206e16a8b17139a206c08084830c33186437e481f856a3f5c75747b58bba1704591840b13ba194c5988cd107a22d4c7f184068c17159c11285dd05b607a403585db059a182c40d8483091e286440f83d119a23f8c3da4a1984fe31cc663481b8d3a04f42d28f091ee5182e2b382cd00d6061c30589f1091e341a305c06b0bba206c668856703d20fcc20583d1043e286c66c860a903728741e989fa8acf07a40358567103627060c389a2903701ac0f485671036126c2e089c1148a040466883d114a23f4c20349c180d607a40c385669037061c52145678bba174450c85dd081626b46688a7302021704548840707a23f4a205c37b0c8a123c1e7840a844b159c112881b07a60e6428a8a8f030e089240dc22514de159c104881b0a2a2704241848f198e1c3c388866109a2025c6b249c18bba07a434e83d3043e33444e0481b83d20fcc2ee8209049209dc321828b16a2087c40d826096a3040456d422599da29bc2ee81e907e62d441308483176a09dc1128515165a2ac408082d51881089613b82251a5231067e0853296a329bc2b38b51176b292c28a8a4e96a3087c569caad0a2a2ac210fc13d0bba0dec1f982d50b2a112438b85330906087c1e8840a94df29bc5a5851516a129be0f48a6f0a2a2f5c57d8a23152e0404628865f1ff61ea409e8187196a3012537c56703d20f4c1248c0f17c233445148c1e8acf01ac0f485671646207e5cc89fb15a629bc08082770516197c7fd87a9027a061c65a8bac8acf01ac0f485dd0ace290c58b89cd154a09dc08082d50516197c76d8ffb0a6616542418df48acf174403585dd0ace207c0c38a19a11229a240fc515049208243218d071037120c663871109a2025a321c2d10b2217442ed865f0cc23b6c34384d90ce60b9a2b3c18721122e921ccc1871515025e13b8e9d0daa32ac793828b012e03440f5823b0c8507a61f985dd03d218a41cc86cd11822b940cb8702873307a468c8567103617442e585d70bba07a4314837b073215a42cf83f3103e2864076891d88b20aaa40fc87b0731159e1cc85dd03d218a41bd83790acd206e2e885cb0bae17740f4862906f60e6415d856987e61b342b490d915ca33343814399856a07a42ee881f0ba2206c16d837b0c520fcc36681f92112102c07b83990bce2474112851504922ed46208cfd1f6210dc6308c5f1b8533f621c8c1e9883303c493873b18192ed6588905b1715225e04a810690370fcc8718d188acf084c43d41e987e617740f486f915ca03dc2e890890c720c4c26a881f00d637fc2b38aa5030e2b2a2b3c06b1bda159c58e81871749159e37e84470dee01ac1f985151d763fd475e8bb483d3207c2ee8f8103d1093615d8567106a224c44b889510be404c40d41e987e62b9412685e303d123062cb842490f70fcc0c4481f8bba17447bc831b103e3dc42b4481f8bba3de4193831b07e61be450c8ae51fea43223ecc1871121183e2eb85cb1182183a2b4c3f3214a1b348448cfb085f02f4662406b9a3a01ac1c385db213a177487c83f30df22b947fa840a884321ec5a0817f1159102e1f98420876715a4212406b99a201ac68e8517070e102c68383b3091e10ba205cd071a4a0ece683849507e61774852848f1982125c34d85db0ba215141ed80c50a72097422d83b30ae615941828d2f055e179c219840a876717441f985dd214a175c3568ce903820c541af83b320ea2b94205cc6d026a159c752881e85c30b8468241bd847206f2035cd5d1a3a145c035840b1ae217046f2406b8fb20e1c1f985dd1e4a01ac12647d99aba347428b840b188235c418a832507e6177485285d71ace1f640d584cf20ea33f453c4d719f4a2b6c0d582791afd310668e8d7118823e926b8cd1d1ace31060d58c409acf176c14a8e911ac33bf4697440b9aba347428b83870bba2c045ef82790202102c1458307071a199c67483e9060a04f434c4d5d8a2e09226a8ccc104a534fe16788049a6726fc4e98d05143934a60808b28845f3a3c5eb4225844a08ba660c0bd1981347668e848f1a5134b65148bd29a53146c28b8f009a3b0e1c683c3f30bba11fe23f821e99ff17742e890c914323324213835b18da04e24e0c9c115b22bb45148af88cf315a42b0856f0aea14f2126c679049903c6078814c99f7040c082802e99f311f42544cf588d63c5a675c5851b890dee1bd90b299cf07c46e6469988e61a62671c49b0549337e0318d1c841701f41054cdd87d643422b1c56b0ac643820cdc19b21213356292823499a7) (ReplayFast.packedGroup 6 0x37c72a83110c4e185c2d4838b1e1d0a060bf80fb1676050c715810907d61c1400283a684c32ad40bf886c834306844ee423f87d63bfc382421f859e16d433a857d20f60b141408cfc834305fc422417b987a310a01ac5dd0ba212a2018c031091e19141f98423084e166c1ec8702806300d40c38035053e16d40188cd102f6167c0d0823f0af2161c1f985dd043e26dc4d1846f18de0b542f289cb0df207e42418cfe843f16d41f985dd0ca228b42379026806b0a7c0188cd102f6167c0d0823f0b3617742eb85cb0ba215a401a8aab1492098430584750e16087c58d4569853e00c4668817b0b3e068411f859b142e26fc4d68ae711a500d62ee903f220e16d41f9856915de28d48138475159607e41e48307006a2bb22b4c26102b61bf432f81551f7d0a7e0188cd102f6167c0d0823f0b0e0a7c50e8af5207e09840ad8020853f05ec2cf85dd07e600c414f81a08acf41dc4e4429f8d86061c55a8a5308de16ec813423f9f26177421c823f14362bcc5a18a91207e2864241869d0d9a04f407b8812847f16d42ee823f030e2acc23782791f523c3a11fc18713b506860bd859f0b36161c6688031047e0a7c6a185670b6a17742378f4d1ff6061c0d085e509061a7409e87a9216a1a342168aa6834316d421c81a10d19159e0c389db1a5210b44e7423f806233440bd85870b36167c14f85b51a8608242b38a1b13a627fc50b89bf0ea61d5c4d6910708e62b9c2f290e91de60ec411f816903063dba2b3c17b0b3e3344018829f0b6a40fc2b38df115ad159e0bd859f207e3344018829f0b6a37c40bd859f19a200c42cd829f179e2f2c5398ae712290a7e14f8a1d15ea2f4481f85bb1be10a7e6bd829f0b76159c4e4429f830e27743508b3082f73344018817b053e35ec2b48f3c8d87061c4ee45698ad22bd46bc8bd08ad3159c2dd86a11d95028e07d80a2853f05ec14f80310bba1b0c51c817b0d9a03dc2b4887b168a277455a846f1b3d21ee762818715ea40fc54985bb0dfa0b34787865f1ff60554861465188de098613c85bb204a1be20bdc5dd07e61b0c1308a3919a200c40bd865110f6061c2418a1b15e62864548856902fe22ba2b4c3f30bba07e417c85d70b9617442b4862919d921ee5a18ab313b615fc2da846f06ea3cac6d386f88ca316d466880311a8617b41ba8f2b0ca235fc5594651806233440c38d430b6a17b41ba8f2b179e286c8538af2831f3cac6bf417b8bba0fcc3618261090600c42bc85b5031e05ec0f4837d0e1e34442968497092a42946608c4082f719440c785dd07e61b0c1308497092a120c01890a502f615e42da846f06fa1c3c688852d0ee631020bdcf670ca2063c2ee83f30d8628e40bd843703f20be443d827908de16d40188f0e90f70fcc13084951472272c314829282f719440c785790b6a17741f986c304c2125c24a8483006242940bd874908de3682328c18f0b1217740188aab13a621ec67786510d9933be0f48cee90f7063c4e98aab04f216d42ee86c30062175c2e585d10e1637c4593470b95560fcc130848314721be40fc80f705f21c2c43d8359161a15a421e88768e17274c13c8a4905160b54385865e831f15e42da85dd07e61b0c1308483147200c40c781871a661c3c1be857d1eb636f44ff4d8183460ab20c7cd8108de17741f986c304c2120c0c78d0504f22104387866102a20a2a0c7c5dd07e61b0c1308483031e441c1a0418f8bba0fcc36182610906360423a8acb218218a455e837b0efa125c24a90a50bae172c2e8856910ca10f46cd818e9b0315e42da85dd07e61b0c1308497092a120c01890a506fa1c3c6888cc11b351b0e01883f30bba429409e812d0906125424b85e7029200746c085790d8616d46cb8da186fa1c3c6888d9b8a5a31026cbc46f08e6366c6cb86f9164d366e37c89fe9b2f210437c90c090833414420908c8d8704b42f386c308de11cc37c8bd08d8704b42f38cd10d86272457a86f90acd1b0e6c0812d0bce120c66880310b76365c5a2857906fa1b0c37c81610945365e76285bb006209e409685e70df237c47554d8199a23e4c09685e7090604f466880311b01363616785b51e9a17946c3cffb0a9a41ea6c0c6f90b6a350c2f6837d06ea3d343878f2b1ff635946bf82cf210641ea6bfc0c70dfa276a6b2cd6515e535ee5158b0517c635e62dd82249ae315f44ff4d6788de2b2a48ec46f15e5229e2eb85cb12391ea63d48a3d114e42d23d4cd650b2a1ea45a94d65830e2aca69bc2cd218534a62378cee9a4b11bc5e84c418ba2176c6204d1d91f206e45944cd39d5605448464abb830e20c2537c0fb10e60f5e0c3889a860b07a416790c085ff155c78742538ae6096a126c2790372334a112c47302022aea0f4c4731d9900c6668803080d72b1c2168aca80630f5c1298a6f092e123c112859f07e6177485285d70b96176c0188f7100d633040f48c8505fe0c120f4c573050a3ffa035c5cb0bb631f46168ca9050a31ea018c253044a167c1f9803107ae094c112859f07e61774035842506863be409983bb15c901ae0f4810907ae094c112859f00d60fcc21283431df2093267ec4ff03f50bfe2cf85e7220a0bfc15d8133194a10921ebc3d104a50bfe882825a84a70894537848f092e167c1f984250bba33f451c870305fe17446608495214a176c149869b0a8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e0b1816501c106de59c818b854a00820b8d0671a5d058e0708d3b022e15fc18384b502c61e9c78d87ac82c7159466283eb02c5045e01889d1136e050c23485d10b96038427c89db1a76045c0b2874d0e92277466e8cf9090630cc16a89a302cf436484a8c8a82cb358469d41178ba2172c2eb803101c213e44ed89b70e9a1d244e88d3b07d6166c08b8163884634bc249849109d6310208bc14308d21d343a489dd19ba0fac67c848318660b544d1904705ee4362088c5d70b963a4425a831b20820142070c0e1006903a634f81c1041903860028031090603840748875164a10d427c8b3881d33ee40748aa7139e21cc0a1827908d203ec27c8b2f087a0a2c7878b090cbe199c1e786b507d22c5c227838b02bd03a6074885b086a13e455940e987c611940a1844d0d723cac27c8d7f086a429c41840e1800a174407081cd01d22cc45a9843107b22c52074c00501c217440e6803101d22ce4592843107b22c2a074c46901d2174407081cd1a8600c47dc84830222155c1f18b2f139e050c08b844f02c60df434a870f1a22141c59641638ba203840e68b2f01d2120c0ae82c708921c5c68884fd165905762818b2c822f273c2e880e1039a2cbc0748d4300623ee424186bd082a112438a837f0d22344427f8b2c822303a42e880e1039a350c0188fb90906044459789cf0b1209e40a183d5089a1ae435e84d308921a442808b2c822303a42e880e1039a350c00280311f72120c1ec83d302860f5422686b90d7a1aac20c81110862031c5908309081104464e58b0702021a641c6840881d3174407081cd022e0012070c11b00623ee4241800501d2044415a80e1145a26dc5548f6d154e037c2c8857f04ee0f8c32f8edb0d6a0dcc22584e30a0a2ac2070c49b01c2268c5238a45020211a40a183e320361bf2070c5a105aa0574592879b139e1e5c47c843f08d2050c35980e10b4a0f9c1f281b7035a0cfa0aec2d5024627440808618824711cc0a183e301c1044624185d101d2124c16d8f751e0a044408bcab3154e10c41ec8aa28223044459c8b25148e274416a81010edd044623481431cee412416a83e31346113408086c50d7103a65298ab513ba2cec598865307c611940a1844d1a821ae2070cf332185037e51680dda16e26da069c5a1056903360a184691865029e2cf806300ca02ec21282df0aea0ab2019c0b5207200ca034c9c702022b7202dc9c902022b7a01bc9b5020229f2002c03109e23dd401b8e7b00b60864018800509e23dd4113820b006e39c406e8223041201a41488e551c06399c0c8811b076a3e5c0b280cb1cfe045c3eb82430c4e04bc3998fe90c2e371c0f681fb0b520d941b3808b1d0d01a6018800509e23dd401b805b044e380c11180dd023617742e882db1cfe12a4248816701961f5c09781ed00c6093c03440a3821a04da02dc031000a13c47ba803700b639541488e730236126c1048e7b014e028c0668dc7019e099c0698171022e09ac31640d39cf639fc1518e6d03de239c2d288ca819b046c0978e2b01a2038408840a7847a08ec73f82a31cd9028e018800509e23dd401b85dd0ba2028c6e3812f095241a471581591cfe380c14c80d30239028e01884f11eea00dc02d8e55052239cc0518e7f054614c473640a3806213c47ba803720d1016e01884f11eea00dc73d85d118d900de2ee85d10952054c01b8e13000a00dc0518138806f126c002849302a6016c08d820902c603340538df70bf2189c3168fd51e263fa47c1863d0c22062c01b8e0d0432088c7058e0503221d9c2f08e091c2e093c16f4037806e0b947028e17043a3f0c16d8e0b1c120a440f780e8814f001402d806702660f4c51b405b800a054c0a8805a814718341e78c9880b7046c01880a30bf23c4c02d80a7025e36ac11082291b9e06446e540a79be608841148e37032238ba02dc0a301ca016c03f80df025e029a06fcdab053208a487d8de31b960dbc6ed40a780fe04f43eb8299045243ec7268e2f06de3922051ce23025e3702049cf2500bd00ce2cf8fa7003d001624d80310412028c2da80a719ba1b4c69d810701ee037c075823719b6395402d823f1dea001487d84831d0e371c701808302460334019831102ba05943138fd50c2e18f4049818b071636341c0882f10c6111c1b4827b067d08de01880a70da634043698cdd020e03b406f80231a760fac2ee85d70b96174425484931dea001487d8261083a3bf482084ef096a283c1e3823700fe054c0b18df71c36387c6d58c67075603343b142619a7643ec1f588c11986167c15b8a3283b7211c44c81011071029e018803509263dd408480a705b60b7c1288291046e097c3eb8299050238ac7118e3b1ca2393403f816301ca034408ac3ab1f95029e01a84930922029a06bc1db081620ba053c0311eea04243eb808505320884114822701ae09840628237022a09741408e2b1c8e388c7288e2f1c9a38dc02d8191014d0a060a8811d9caa3a1c7398e89023a3b0a08ac11502a2395473f8e711cce39cc736811d03d6190208ace2b1c8e38bc71b8e3b1c6607ac08a4261821201840318719052d076e07d80fd137506860c981da814717742e884a9034200c410484931eea098413c82811156050c14f8d3b0212028c715429f915611a47dc8ef5000a43ec7438dc7001a1f5c7018053020e) (ReplayFast.packedGroup 6 0x2ee166806980d202e633a81512185002e07b86d3059a17442ee800b1422281404bd0990245002e005810117c5002e16684a90906331c387867502c6430a002c03701c200d4166827f0ba21774002800b09f200c404b80b90516197c3308edb0cd63fec3438ed7218632346518591208a331c36a8c9707620914092905e817328ac50881430b2a112438b9099198d025e01b80e1006a00c42e885dd008a025a034c5dd0ba21c3c03440978b1a0b3428486ed0dd612a433a8edb0906430c6828143142501a684c8d0480b743ec12c404584fe0a2c22386f70ddd01062418340806b17442ee909901c217442ee803709f200d402280410b1a345c4e440418ba2177407084f9001600dc01a804500820d02022cb05138e314432f84a91db640ba020c58d05a2345c2b3403581c217442ee800509f200dc10480f70da6016c168859100d200d426c870f0e22198426884a907b2120c04b8190806b17442ed852d006a120c7298caa806f17442ee84a901c2002c018804109f200dc51e8a3f0906124c2488d491a2214b43b28c40806f17442ee8037059e00d424180bb01720b8454384690286011484640b9859e02ec07b86d3017102ee4d580cd136502e60808a7b02a2210201bc5bb151226d401b8469028609e437e8f0f0cbe1ad47fd86910952120c2278503153d00de07b86d3006d029e13f86610cea0a2c86180f702861b4c0a040458cf6112420a87171b7e1132020c00b0ba2010400e8013199e043403081330fcd010602280a7008a002c16d80610da604dc38c8040814f018409c8d00808b002c15a4041856e32ec10b8e3c8017002c05c80a68017002c088804101c202ec16783dd079a06840ed80e9008a03120edc4930d750686088804101c202ec167800b07ba0f342cf85dd0ba203a487b85710952031420d81df0a7213ea074c0b301d1045e0ef85392069044602080e101760b3c00583d907ba0f4c26d859f0522172c1f58cdd0da634ec6628cc3047e283c24985e7185a12d4748811100ee183c111821d016a076c16f81a11bb2397c2988e968177002c1e980410b76167c01880bb07d633743698d3b198a045c50790d8822f03dc2e58c2d022209d43e58761102241bc3e940bb8bba174425480050016065c1ec81170926029c05d41178f8a1f8c218881481770f3433e80458a723102005c59f001634ec77e8cc28017167c2ee85d109520ed424983dd0016089c16f84250aea0abc66f84f30475002e01883b50b3e17742e883dd0952124c0058221008202d405d81fb008a10942ba82af08b63102022c3d307b218ec00d8cb10212011408b41fb817602d41da85dd0ba212a42498228801713c400583cd07ba0f6466f84f320a608ec05a800b079a0f6482984f107ba337c2798063045208ea005c4f10b3e0f640fd84250aea08dc00582ae83f718ec21981fb026508de27885d10b3e176c2ba8d07055d08862cf8221084e109424984910aea08dc15782df016a02ec12f8c40846f0884213849309220f742798cdf00c608dc11dc0630cfa235c042822a844300c42cf822109263dd41e983d90c76006c6588efd1a760f6431d81fb086604cc5fa84f9057508de05a822984ba3102113c3dd07b21572110c42307b20fd431d41db85423bec09c41a19d2639d472b8e9f048206820b1c14302c5059616f90a082c72f140808a1082832f1c0808a1281d3005401180b5021a0b7c49a405981d20842022c14303b5010627c803100821e343bd846900b201143c44059938a1e3a022c51707a61de2020c031006a120c7dc804515d2271c234804101ee2c042bf83d315a2145c17f8ef0808301144e3857f00622ba402080350bba120c2ed86d3026632b456e80db07c62c047788ad1079e326403b801b0709011602080310bae172c0b286d3026632b402280590ae634bc25a8ca480b300c402282190d7d01167b6804500b205040b187b48433036c1ec809c82cb01042788035014e12440b24191937610c44dc416581ee167c01885d70b9601640b2819107b207ec1108213096a413c10c4221884a34bc1fb82198cba1afa0fdc02b003604320c8c59f00be0fdc827833d0849059666e8d3b02061a7c0b34059808a050402c89bd049211a40b1c515138905065718af708d2271428b83d31599016639d88eb0c8611a44e2404591ea27245818afb0a2a437a020c2bb0081010e02d828e808317742e890f7008a167c2eb85cb07be01041f58cdd0da634ec1a98167207234bc453825a8083011400280311eea038408480d71c4e010c6d8805900fe035c084818302fe054c430886b10c637cc218814105320884114822721f6390c71a8e2d1c7238fc1768191008207c43b84043821200c47ba80d71c4e3fc4021811782a637ca022c5d70b9613c408b8163050a0112051c013003a01840514045826a011409c41638d823e1c31241178b3e0fac66e86d31a76331408181670a82094a070c5cb01c2045c0b1820b0ba2177401884f90da603dc69d8cdd09360594145865f088e3fec37b8219046e2ce43d981fa846f0a2c22386f70cbe1ad439a8b3b028612a4241844d0a96008210ccab50e6a2aca105c27504ee09e46458a2c83f72d4c3d78143216a059c21c41ed961e06de28a8b1082c7045c01880e109f21b4c07b849b02c605960b284691551059613c8469036d)) (q (ReplayFast.packedGroup 6 0x2ec59f858b04f20082022c0a7000a1df401b806b001600c437e84470dee02340a18b6d0fca011453f80bb1d762f9a046c08d006e002c03582790062062a046c037001601ac37e865f1ff609e4846866707d21ad405385bb000a17742348f0f02be02345be90f901e60e2c3348bd081e700dc005806b0dfa197c7fd908d000a00c42ee90f9164617742ed831f1851029e01b806b0016001401880a7167a2f940a186fd0cbe3fec8468c04814f00dc00585a1000a029c2e0851b01e62c3458d8629164e23f4203873b02c103ce01b800b00d61bf432f8ffb014e1454002803101e6050c5f440f3a11a303a053c03700d609e400580311b3e008423482a480d700dc00580050062352c0538ae10b7203e400280a700d62bb428a8af080d701ac1f58005014e0f240798aca80d700140058037014e00c46a58ad7080e416457085b901f20f44079806a81f315e43b640f38a2e2bc2053c187014e00c40028d4b006e002c7148aa681e30bdc83340a7806200146a58037001617742eb85cb030e2aa42dc80a701e2348451640f1806200146a5800b006e172c2eb85dd030e2aa42dc80a71a8a1ddc3b980f1155e162c630820b0302216c3668103020a1a7c56940f18b96177401880051a96061c3b9877707d61b340fc8053060e059c25a8aad01d22ac2071c3eb0d9a436467d82f703f1029e3bb877307d610ec21b86cd03f2216c55183070c5243e41898aa5155a33ec28d8de7204e2abc6668a2c80d3416c5624037800a00dc4df805f830e26da01bc00500623e242d0800b0af216ec0348a090286029c4ff83e3006e18cc3538f4d02be310c2048cd9071a0f444f84037841217740188005001600dc03480a700be28244ff83e302863e242bc86b50cd211341b1848301c61bb422e895502be02341c5864713e1038e07880e3084d03c62d08cd90d462872071c34501e5017e50489ff07c6050c2dd811b1f1216842bc830708121a9c35884130d6a10641bf8669089a057c1c5848300be03c40a68e2b19b210c4071835f1b5d017e02f80f187ee3bfa053c005006201a450481430eb2274c3be80371f1217742eb85cb07d61b3408181f9020a029c07886ed01f2059c37789ac81f31d643be854101e73aec50b40f18cea1adc86182c3135a155c61c86ba814f1d643be82cb059a02e44d64069806203e40058143030e01a405389cf085a310c7988fe4814f00dc03481870e9a1d242ee85d70b960fac36681f9014e0b2c05c89a305aa277205cc10507d6167c86c816705ee15cc6c08cfa814f03344ee4069830e12144ee4037800a00dc55d883a806f001401ac18102fe274a006c42d1885002e0348005014e002c01b81811575002e0188035001602e400285a100d2029c66c80f70266326400640b9829a03cc01580f0806f27fc07e883a801701a40028031014e00dc10480b90016282421689fc801703fc21689cf140e0b3c00580cc81ff27fc4e987570ea628740a182cf019a120c2448487084e0d1450b85b10e6a14d437681831f32087a05cc03500d200140538037006202e44ff89d31412050c5a882cf1a7e1a8c44484830dda1bdc29686bb0cea1adc22b83f70dce19a464b814d048a0d8c131811c8173029c01880b901f3061c4e840b9806200dc05380690172061c4ee81430d162a1205cc9fd139e02e45034035800a029c01a89c1135903c62cf80f11eea03040bb86e102ea23c410940e98af23c6a062c0151b71029e07b85dd0d9a03140028031014e33dc01b82790b7600d42d0857902022c9c59287990f3a29140a180e91fae02ec595858b0a121bb433a86b72176039e163815d01ce113a074c0a702022cb401b80a7000a00c467b8101164e2c9407f80f901d204441f2854b006a0824341814301f203fc3cb879b04f216ec2bc90b5058e090c0fb80e70696113c326867f082a3bb467e87151a2205f416c411187ca152c0a187970f3609e4596836d0d0642d416381f7069605f40c283fe81d3029c080803700622c940a18005164e33dc07486ed0b4223ba074c6b7089a039e2428b30818b040403480c481c303ec43740c5814e00dc59488f920262cc2053c00501ee00dc2ee86cd0202029c0c38bc9122a404c5e840a7800a177407b86cd006e029c0d583370cbe3fec0808cd2814f176c05381010bba03dc366800514de0a541068d2f06b604ca05dc5d70b96176c7b88c7d096a414205cc4851a7d029e0c385dd01ee1b3401b80050062029c08081431781029e0808037000a177407b86cd014e1a045e840a78bba03dc36680370b420014018818721fa10c45e08143014e42d433b84530e6a3f8a053c5dd01ee1b3400280370b420b3c7f1403781ee17743668036812f03ec43240378bba00dc002881b0202177401b8005103d00d604b85dd006a00dc00281011035025e2ee8035006e03dc00286cd103d00de07b89b702021b345534035800a00c401b829101ee16842ee80350d9a039c5938b2502c241240534035806200dc01a810113a2050c04b40a7890a033204bc58d0b461bb433a859513b900d62ee803480d317747d4403581ee0a4401a82d50d9a440a01bc2cd017202ea01ac5a701721bb2005c9ff090a27f2002c03101c213e401b8035059a00140058069001603dc3698097059a029c05dc6ed0ddd025e16685dd0ba202ec5098097140d) (ReplayFast.packedGroup 6 0x3fc5bb40f384fe169c0b680f315fa1bb437b83b10cea115c866907b192e08e40b7423f87a62ada0adca61047e197c13f815b051627a211fc2d51db63fec2998483047e430a121c48519c908fe09e85fe82df03440b7423b828611a411d423d8202008211dcf4d1ff6165211bca57086a212a07fc52d01fd08ae28487350b1a298a034c069148201a415f8aa280d301a4166905b14c508a613b8c34844f11bc6274223860e088607b86d8843f050c5b7421d860e03dc0ff421b87d6077a10bc46908ea2d5a105c46f14b507ee23a846f16b1058e0cf8d6e81fb315c07e40018002058a0a0c0010281048e000812282bf00040af414d80020532092c0010249038e00080e280a3000402841f7800233ea01ec001007900ce000803283db000463240ef800203ba0f3c0010a81077e000902283b700041e5401f8002007a0d2c001208d0686000869e832300041e3418f800240e20c6c0010d5d062e0008c7a830b00043c1417d80021a6a017c001005d05de0008ed88147146c28a8b5c80af11c418780a30a92152c367805682eb147428a896e82e70c3c2388f1a82e316d42db8b8a826f061c5be410b8b723bba069c1dd205901962ba83b280c703ec010406188ea313a009c4790dd10006009800118e5007628b8c4e800300041ec821a8003004c00e82b1000236cc398874f00ca00040dc87b903661cf429481ab02e2018c0308ce721ba34c42b985650f760abc2c58faa80cb004c00e874f056236cc000873100ca1eec75d858b0dda1bcc33083bf0512155413a87c10216139406984e6821714bc3de40d380021eec03184e118d60b2c15640658002167465487b91b5a42b46ea401d8002019400e8cd10f7d02f62dc90a88147146c2a9406580260ad42d583d901790076069801382e616bc0ba8013003a1cac391806508fa18a469d8d0f21f21c8418387270e5101960ba8013003a10bc391401d80c204e2009c061002603dc09b83fd0e31004e2d7817507fa004c051872a80271e1424180651a5e0ff4051806500c60074009810b0e5a390471885590e521384786417580c232f20b9c061027232f438f417184360f643c84167857a0dc20acc1591c290576199832f0a4e34c2023c04702ba36a20b1c59f084a34bc2b6857502bd058623e81fe82bf401c851415d9df606641ae8d2f04a9053667d81fc828316f42bb812387f6048a092cc4d07ea363a091c3f9005d047e1d08656809b01340e4411d823e374a088c57f08e604040e940ff9e1240d207ec4ad03721322079c5a71dba368a05dc1711e1102e64a788f2811b231446d81b503722522035c5b513cd01662398b96808b237c472842d11b900f629480591ee231ea01bc0371762147c4cb40378a3a146c4be4031a03a265c28c8c14801706ac19b4005800a002c0188cd1017602e401e80f315e617740358bcf008a03dc01b404597d6050c0468045152101ae5f58143214e197c7fd806a81e7061c05d404587d6029c02281f88177002c00285d1017613545a140bb817600c42e8800b09aa2ce205dc00b1e5a02ec59785dd01e643e407e832706360cb401e8ab302862d343d787b30062240c0c0887d014e1b3452882b519f6040c0e881bf029a39a40c681e7196208aa07ec00b1e5a02ec59785dd0c7103ce0058f2d169203cc28a8b4e81e7002c79680bb165e16e401e800b169a12b41f580b9156609e4002803119ee15fc2ee83751c9e3daa05dc5d109aa0ff4005800500622acc0a180bb1fca063c35c40f1859a18c476840e79a6e309476840b999a202e2065c57b1e3502e600580b8807b002c796803d0173276c0028e84807b001400580311e5a3e2c2ed857f007a2acc59c8b430b76050c05c80c7165e0f8c05d8fe50d72105479586ab051a10240d58d3106fe130c5a440bba0862d4a05cc00b1e5a00f455980311672050c0028b431f16176c5a980bb01722d3a05dcab30b7615fc34a837f1e9a105426f86a50a0e2d3a05cc5150a2e2d2459084b5213d023662881a51a6d00f601e8005001600c4796808d030e2bca046c6fd0cbe3fec0358143030e2faa035d08d030e304201ec00500163cb42ee80f70202061c01bc6cd179d002e01e803700d6002c046843718c5029e1f580a6811b02340358037001600146cc8b44814f07e486c80f121a9023601b806b04f216ec005800500621bf432f86b51ff6061c6cc80210a960a9423481431e1e1a442288503181d01161ac90d8807b01140c3803c808b00f401b806b04f216ec0058005006233dc0228f0f1c5207b40468b290a2a2cb2046c037001601ac37e865f1ff600140188cf704f216ec78785dd0bae172c31c86cd0c5210bc05d808d014e2cd43d38181028621e416182cb017102ee37e866707d2197c35a82790b763c3c2c68c61014e2cd458e814302be127c1c5844e814f146c28a8b1e811b292c28d8a42808b00140188cf7007a00dc0358279001617742e586fd0cbe3fec02283eb21f21e443c98b0b02860604161886f0d9a040c082869f03f2059c15f8a40808b38a437e865f1ff61ad413c85bb1e1e2c940a180e6807b00dc03582790016001401885dd0412029c0228cf7161a2ccc3cf90f902862c9c1f1808d14921bf432f86670d6a3fec1f484130cd21134161815f08120ea40b982d3019600f2046c00500d61e8c3be80370016))) (q (q (ReplayFast.packedGroup 6 0x11bc61545a98b6e30aa2d3c8bf220206d449d44ed9a760c1c63f82a909d9165628c851712b50c261848a1c8ad3274c75489608acf354c4f9455d9eb60df22acc5190a2e252a2a9cf7910a1153e50189ac8a831464440453fa10a256229ccc55049102ee25a80ba8a6b15fc6a9423b8aca08ea122c59b0489015e21680568787151c1e1418d858a0632069c4bd01a50dee23d837a858b12dc16245338b96171c11a44058bd61012298c57b0a9d141623a86c688d711ac4414503849e238a1e1c5bf078514062bf8ee089fb16ec331433588e2193a14cc46913dd0a4e2928706821f0a5c14980c1021e0a6217ec2fd00a60cd2206c57705fa10346c544fb886210f445241df8b7a29340ef44f388de2f32278c4691a2913be239846914e113b62348a8089d729d42358a8a89cf15f453a44e588de11d45d444e382a22a12270c3ab1fd63f321b7c47506dd137e0808c891be11346469842d119d10ce219842d0876213a244c9ad085a26a2243c4731da911fe239847513d911962398e6088bb11e487c445b88de2a2a1f8ca8b14ea39ac4d743ef97a628a46004385868a3dc425a8fed07550c7618e84810a5619c432a86fb07de0fc444b8384889f11d4449444d86423e92225ca15085a280221fce1d18010ed61da902b216e335a21cc46f13ba39ac598429d88e60a72219c853086a29ca217cbdd085a302a214ca8d085a29da20cc18712ed102e1f9847e880f3ff44ff847113e10ffe549842d14f90fee237847514d10fe6239847517310fa62398e6287cf11cc42743df88e611bc53943d588ea11bc48643cb99223bac5a343c78a32305a1dac5b50b6e2a7a1d9c47308ea299219fc473067d0eae2cd8c70875311bc2398bc8874f11cc23789148743145c4ef438d852e1be21c5c38b12d2145c4b7438b8a32147c5ae421b8b0a086a1b9c1f70d990dc623a846914cd0dbe2348b9c86db272c0c389e283bf0fcc0ef4147828e435a16fc2df04590d9e0f384f68623240418842b7856e329a1b2c47308de27fa1adc02f0342401a1a5c3f705c105de18d8176867f11d4485433d899e057a188c1e3049e08b20bbc4b5065a05da106c46908ea2e7a02dcf7100b60832184c9bf059e274a17fc1e3201e3e8a176c521041a358414a42e592ee10b44ba42e18d76419c0c442df9cca08c216cc18f19150b4e2cf83eb05010b1618c8ce8857f12e40fb40bb896e02ea15ec51706d63a6215bc04706c10a8e23b85de853f061c47f429d88ea2e4214dc943130228a44c642998bfe0ef414bc3ed08f22b92146c3f3092e1b82140c5850aee1724134427b8b0a16f41f68576807700ec0a3426b82863b8a0bbc58502ee0692133c3eb18990986131804c84bb2bac5d94259a0fa013212ac5db20f9094e0028232847312040ff826903f20c5c0fb41ff89020fbc0bb81f7065207fa051c23901462e02026c22d009a08c2122c571083613d211fcedf049108ee2b884ed085108e6051851716b508ae0248132843f25e41be421599ba0cc469d420f9142354c446418387da060a0e7c51f042906de19b8689192d064e0ee8fde830716142de85fc82df11b42358b9082db16d47a7415b8b6a16dc60b4137868a4362096c47514a903fe23789e2819b06ac80c404180822c4c06680f3830e2dea066c0411586298413f8b830af62e342f989e901e6033428a8b8881e705c45b48df10a360f4c5af40cd88fa298416a859102e208ec066815b16e1033684c85e481570c1c69d4069891e04b2020c069015603cc09b8041047203345878b0d08de06dc4e240cd8b1a061c07f8483019a3ce45b6870f0df2198407b90fe81ff061c0b685950cea03fa0b6c13d028617fc5b6404180d211f42f98041095104de5c28b15026e16340b883d316c2146c03040f380d2298c52e8a4101e6061c52d40f38b1215e42f9847d07a612a452a84830a3611d42f240ab80d202ac079816d02de41647eb8d35030e2d8c23981830a2a2de20c1c57912aa16cc24180fe82df01a40c1819302de2c2423989c50a360f4c583416f82e20f4c0e78b550a3611d40b741cf87a605c4239816f0a36073c2ca867708a61bba0e7c13d028632d45ab41938326165433b84530455064e09e8cb5043d060e0b88abf15722a8c23981cf02df17cc2bc837d1de616cc38782630906368c254852d0bb215120b6c0f3015615e40b88ac5170a2dac58a8fe308e605b469b8449070214545c5416d827a050c65a8b7281e702ac5318a5d14ae417423983d314aa146c4e240ab80d205b42c680ab0b461bb437586750cd605bc08d820f111208e413f8595219a308402e829b02d6064c120818301e616342d186ed02e207a44248c6919fa1aa42fc42399546061c55e420f826e2c520b7c06905b6402a055c16d00d202ac08d816f0d461bb433a823f0b2a03cc11c41838d461bdc22b880511120ec4376817116ca2c3c2be82e709fe083c0c1853e847f05c455f8ab90afa073e28d823e82df16345628b8516d611cc424851b07a62d82055c58d00d205bc351880511121bb437586f7076219d43358457039e09fc2ca90cd053a0a6c03f80e5048208e464b817f015508e609e8143196a2c2a0e7caa302fe21720b7cb1502fe222a0b6ca6314ba28bc5208a570b1211cc42481870a36296c1e98a5481ff163433686ed0e1e1e8475d84d9039e) (ReplayFast.packedGroup 6 0x9b6136835187d216dc2c68c4f0a2e27341d08b1685e70eec1a8426d803a1b4c07b8d3b01c214a418d82a904da05ba172c4751a2e27320b7c0050e0e018616d8002803b16dc29c801d00c20b945c78c8680c3163428486ed0cc20fac030843712ee0f5c643406187d6163428486ed0cc215e41eb821f190e0e8c1c5841f0356113200ec5390b6e163402e811b0a121bb437986eb0cc20efc00e8b8f02de321c28b846d083e31440d5803f1d2242dc179401d8b1a1424375866b0dda19842db805d02360fac1eb8c870a2a145c00e89f1174a1f3413b841f18a209f423881ab007e2e6c4868e91035a2e9c258850103a20f9430d401d830e14e42c6846b1eca14e42db858d00ba0184200801d163510062db8437189e145c58e8795160e00f408186de80c33d942db858d00c105be2c685090dda19842db816f1c3a321c203801118a210045e4416f8b6e10b47978c87080e00440b7446d93da10b44f8446b8b6e142423686ed085a415423543d788c23d147ad42f384ee19ac2db87c712162e4c1eb827d035a12c428084e905e6186a29cc5a1056a3ada277c6610b1a15e437c8f7901ee0c1c62887ed0acd10862db842088e31be47bc8c3b0206041418d8f71005d11ae2bc837d08d611c458d446d8b6e2c9c58b851708da313a24ec975189d113e28b8acc888706ac72544338a2e254a210c51708e2321a1f3c2d103d50f5e5c981d112150e8e4a28c8683ff0e8c44f81ff07910c764ea90b7165103862c685090dda19842db857901c2314428a87ed06fa0c1c2348f7913a10ae62db8540846f16dc2bc8dde80c31454627405d857201740308857087a10d421d8a5f14f22a3c314847d1a76099c53690f9060e2a646f38a9480c3017415c8061046e2284443842d07b222b211bc58d00ba14243768661084204b63698de10491018602e858d0a72142202ec2b900ba018409683e7046e213c218884b0866145c1e7884c825b0174030812d0eb6213428b8475046f271442c412d80ba018442a812d0b122162096c5150b6e1fb4627830708d2154a030c05d057210f421a8061148a10cc11b812d0a2e0f3c532412d825a13bc24783f314fa3af418e8a76825b271453e4061857210ec21e805d00c21d6c1eb847d21f2298c096860d14a90f5e3ad85b714b60fec534851707ad018615c843b087a01740308d3b060e110c52e90d314c5110e69d83070af218a41338a9d0a121fb43768d5314d501862db8a8b14b6018428a846107af313c2c5826715190c7639a86eb1db61bb47bd852f0a163c1c2d88363088619146ee42178fda1b442c489b4841f27140658a9680c71be47bc80f7060e1b42030ca8b14b614541338639200a2a3202ec5b70af2163402e806100c6142437682170a32313c23985190b6e083c44083d31135085e2c685090dda198441590b7104506c62c685b7189d018e0bf82b9086a018402e858d12ba142437686610bb6273a030c05d0b1a16dc2bc8063042e018428486ed07d61d6c18e8c8708c206c40fc82a91ebe12746a98890863b146428b882880c3085c031805d0b1a16dc41285190eb60184438421780c601742c685090dda1b2433083eb042e34647ce80f7060e31442fe42178b1a16dc4bc8c870a121bb42bc844f0fda0c1c7bc81b19aa611a4447406380ba16342db82b9087a10ec03181b108fa34ec3ad90f907160aa410b8c4e8363163428486ed0b6e15e43ad89770362354c5ac41b1a1f2118464340638b1a018c28486eb1db61bb433086c9057210f40d88d3b0da60c1c07b8c7f18a2279451182671b4614bc50f41b18bce0ae2031c2b9087601742c685090dda018c2c685090dda19843648d3b0da60c1c07b8c7f01c331444ea40638cc215a459e405d8b1a15e403180e1063a0f5c28486ed00ba354c1e9883480bb163428486f708ae1bb433a8661083e31440d58011113a14a485b80051c962182008c58d0a121bb43308c51083e00fc375866b04ee01747bd85b70af21454257868f0fda06c42be8c870dca09f4234801087af16344188873074309dc11e431d8b1a15e428486ed0d920c746a988351a761d6c302431d8b1a09dc09f802081c3018c2c682b90a121bb433080e1063a0f5c85b860a863b20c485b887281c3163428486ed0b6e03842f584610902321c28b87d881c31984418887718a214d421b80f701c21954438406385720c740bf84350b1a018c4e7431d8bf20ae421e858d0b6e11f428486ed0cc20c7469d86d321f21d6c15480f7042e31441d08c86863b163428486ed0cc21b242bc8d3b0da60c1c07b8c7f18a2279418e85668bf30ae421d84350b1a17e403189fe8bf30ae421d858d0b6e142437686610bce17e42308481190e145c62a89f08bcf10ec2db85e708c2120470e8c8680c709dc031460d8a2e2712305c42d107517ae2c685090dda1b242f5883b086e0fac41981f90642181618385fd98fe20f22f5c58d0a121bb433085ea8bf310ec21e90f913c617ae7d48c508bcf10ec2c685090dda198436483eb0d9a07e407b830718a231fc50a45398dda198429c45e197a6245c2a7c1b91d39091e26e84530b6e15e42a78c2b08b6091c2d788de848f12bc28a81b9048d177625a8cea83d7163474e860503d63f722edcfb711f1174637686c9015631fa15cc5a105723ada2d9c525015e09c433c822c8b5f)) (q (ReplayFast.packedGroup 6 0x18c53f40dd8b82091a00ec0dd003a017400880e1135a29cc2d090bf1fa6360c2148ebb0dda198461b81ab1a15038600e80110a7210b40c38a4481bb007400885b70b42037407084890a2a3204022401d80ba1d6c02e801101ba007454580cb060e343200ec437003a14543148a5c81bb00442db8c2b0a2a0e64525405d80220fec008805d027604b428b8011138a0ffa02ec01101ba16dc02e8559185606f40ab80f70df21b7c36c830703aa295421b8a6883ab16dc2bc81ff129a29fc1b5850482af03e40c389ac80bb017400880dd027607ac0ab8a69086e1b7c52a41578df216dc2bc851706fe313c0ea84110a961b7c36c830703fe29fc1b581571dc507fe2db85790a2e0dfc2088437071e29620f5c5b701ee040c0ea851714d21dac21b803d14a9075662780f90b1626b44d88437070a26920dec5b71492290c4d184370a2e03e452081ad81ee1b7a09dc0110b6e30ac28b8e0081bb00441fd80dc825b29942168a6881c33bdc53a40dd8022004c2db80dd18560fc424480cb190203e420188dc81bb0044009801d938a16dc4da820f07d6276407c40138a2a145c53540118022092420f801d0366163413b80210026040448b40138022092413b858d004203dc3698012803b004412482770b1a007401080f70026040406e406788e613ca009c0110492163428486ed0cc23a740d58277004203dc033801309ca1b2c85b84f28027004400e806704921634284845304ee008407b86ed0916198474e81ab002604b420c86cb01c104b6008801d049216342848277004203dc3768661190e04b47db813b216e245a09dc58d0022142437686610492007413b802101ee321c0968fb70b72247c008824904ee16347b38020825b263c4c48a290df2260a009c57912ca2d04514846f165a1b2c58f9081017a024459b8013060e0e4a033c58d0a121bb4330801d0022092413b802101ee019c09690b70da62f4a096c2770b1a008407b85090dda198417790b701bb1b4c4c140678022007412482770b1a008407b85090dda198403380dd216e34645e940dd85de263c5148d19130500fe28486ed08a61b24298401d803a0824008858d00ba092413b812d098207fc06e80210f6a163428486f708ae1bac33586ed0cea198420f8277004200fc1668ed705ce07ac0de40dd80ba004400e8249025a07fc13b858d01b904b6008824904ee00742c6850900421bb4330812d02021782096c58d049209dc01080f71a31037611e8b2c803b163400e85090dd619ac37686610022092413b841f0356037409690b71d22245c5ec903d17c104b62c685090dda198412490b70bc1037606e858d0a121bb433080110259037600e80110492163428486ed0cc20374070d0b71ad9037600880dd01c22ea206ec06700ba0044124841f0356163428486ed0cc2314407b852901ba1b641838471007e09dc375866b023609f407087f316f22fa47488927180e06b40e8861b09660ce41f2836905e903860c3801c81bb0c84101857103f9019e008801d00ce037400882490b1a14243768661175e153c48840dd8a363b02033c58d0a121bb4330824918a203dc0338465076a321a033c58d0a121bb433086c908a60fac37c86d907ae0c1c6438531202d007600e80110b1a092413b802101ee04043698b2c803b00445a085a1003a163402e82490a1209dc51480210de62cb407b83a50dbe1b645888307086e0d5c15a8067027500760088b1f168e004428d84750b1a092413b8021189e03dc0808fc90df22cb2008c58d01ba14243758edb0dda19d400e85b700221d6c10f83d303aa3b3c0c3899312ae03842be41d58b1a142437686750b6e14640ea90c1190d087e00e80dd0b1a14243768011043e1bac76d86750cc216dc0c3857d216e0f4c4df80e11439087e3ad80050a46061c1e9858d0a121bdc22b86ed0cea27fc56b8443083d06c60448085046503860708ed6802300741e9801d01ba163428486ed0cc2087c00882690362145485b8d688363087c00881b084d316dc643818718bd00461b280110751087e2c685090dda19841f5848104d2343407b830718a21fb46b440e189fe368a06fc2a91a75037600e83d301c200742c6875b03d216dc2848c4f0dda1bac33086751db609b406e84d91896037c82440dd89fe087c86680dc84db10e45a2421f939e2cc43018bb481c300741e980e103d216dc2c68509189e1bb428a86610639038600e848107d60384134401d84da00742db858d0af217cc1c582e50a121bb43758edb043e0d441df847308fe0f9c741841e877f163428486ed0cc216dc643849d216e25121a8c58d0a121bac76d86ed0cc21b4c67c80f70906314466389452066321a10fc58d0a121bb42db8579043e10041df42e586a2007413685950b6e1b4c07b858d05ca321a070c0f701c10f9e6a98b991c422e4a1d0c4b10a5e164a136c3a10a52163413685090dee115c3758edb0dda198400e85f3071605bc1f38421080e368c3399028880f42dc4fd43e78b1a1424375866b0dda19842bc8d53173227b41f3890a82df05bc69d44018cc21b2469d86d3060e03dc63f8c510acd0e862c685090dda19842db83a1077e10042108c870a2a42dc4f944018b6e3cbc64343bf853a004423f43a38a4a31721d0c5250b1a1424376801d1a7613bc0b7cfb302dd0e2e23b848f0815) (ReplayFast.packedGroup 6 0x289211ec5f30a4a001411e44e3a11e177a26cc1b31261080e2c182030b8e15da264c019218d130e0a98e148967230c258894f1f2a251a258c92d129e265a1e3c3c71331127600d8da9001d0d6e2c1835a891f0e047818c4e88171a14330857d08e6102a16ac2d50a1901d600a80748913111c224804486d734ec1b54471838206fc01742b38566166415d446d8a4237ba1f3c3e7220227540d98962883b162462742bd88ce0af207ec0fd19e5074e2bf81d28837107420d819e83d7005c0f5446b930e0a3a136c26d1019112e7d78f9704610c9613281ce862b0c9418a844b0315057e294823481eb063c017815f014203d222dc5830ae215ac25b845a88cb3dc401781c10319116e2cf818f04b5112e1ff803303c5110e86c834303ed0ffe2cf83fe887f0c84382443988fa038a21ac65b19c10afe29087fb0dbe427415f42e19ef205dc170443384220a5402a815e86330c64195818e885311bc494416582022612039d0ab016e02d4059808b010e07342e285cf00e60592210c46f08e625fa20cc3eb199a038a1f4c3e9102e06e44114411828628421ffc285055506064c881811059087e2da821e87f3069c06a423388ea08ca1f4c1bb10310f9e26085a687cb18a424080a687ab15d40af4217842e3f82028c051005b00b46b5439182862a1219fc30709910036271800c853b03840d5871c81c3028c17680e113e62ecc17680e101462c741768735159a03e637686610cea0112051c0a301f20a7419f82ed01c23d8c4e283e6867f038417686d301be03dc1ff429d867e03e405180e105da145c76086d3182e03dc6cc8af681f303841768f51080e271451140a381460384176829d01f20e2e1c589c507210e2e124844b0b5103e607082ed07ca101a051c0e105da0a7407c80e105da0a74203851717a60fc41ec80a281f327145eb80f914450cfe17680e1168e145c85c8b4a84430014164421d871608d2070c33f01c2087411090df07aa0fa2110c21d044203847ad89c513f5087607082210a2a381a070c0e1067e088420889fb08fa087423480df1745087601f821d0041038619f82210e6a1bb4330867507f2271439a86ed0cea198423480e1083201140878ac88833043c09643f98a2a092458f8045159d038607089cd154a3d9c6cc433f867e0fe4110833f13f6104486f80210202242a208c51517790cfe11084110b820cfc23f44118e6a1bb43428661138a14541248b950817040414784c31a110f5e0488c788443088423a851b21be00fc010830701ee1b6428d803f061e271448d42218442146c1eb8475138a00fc1838d3b1d890fa601f822300410f5e28d847f138a0f5c01f42218442146c86f90b913b908861f484750a3600fc18388cb044200821f4c3e90a3600fc18788f8807f15e401f85490a8e30c2203cd5d13e5100e1e087248803147428d893c87ff0dbc01040f98202008607c85470aa200821a5c02b06950fee2de8f210006094484b42bd8b6e0af202dc52900b50fc62188de487cf3d7c5d9815b180a2bac2d78c87189e10dc54b858b07ce2e121c8c15b07222f5a1f3c13718250f9621f8d2d14523cba19fd0df067e27121ebc30f140d0b661e182d9189d0efe187830b16d50ee606d83b8845306e411441778b0616f461d83ed1ef233340bb42ed9d220bb21dac2bb1d6d0e2e025838a829b0fac0a643b3860e3e921d2cadb0a2e2b1a1c6c0c31e690b861f5831b05c10be6196831b027d043e1c686f91ef20be4087439981761ab21c9c3eb0b3e40421a9c3eb0d9a0d4c1704391820203e21c7c4750721085e21682168717035451880af040d0e162f9823c86d713ec5b5843511150da629f908508650d5e23a8d66834306840a0435195a20dac574433988ea087a199c025004e12fa18ec8a906d62252181cbb117e20dac60a430196422d3c1b58b3885eb067c18142f388ea11a45d040e78286039a03ac0a900e90b962bd85f681df03bc21142d98a92087a166c4731a4904ee239813a8553146c1c042a397be2f6c2978be281ab0354116429988e611a45e2427d8fa21d0c39f426d8e8a07d43c64269830205fc5a14247915e061c43e423d8b7a0a8a119c46908de2e6a10fc57b1ba1085e21a88b0841f0c04212411d823a39620b7c16f126507fe17b8f1483d700ac19941e783f2176410141d580aa0cc20dec053066505be489836b1241055e2bd8c4482a341ac15540698b3e01a209fc1a105b104ee2348bc6825b11d414c40e188ea11a458c406388e611a44fe405d88e611a45e140138e6e079c0d240118022004c5278a9f04921cd437686610cea28ec022d08d02a21bf200ec48f0c8a0fcc1794013803a004c008804507a60eca022c01d07a6004400e8013008a16dc031805d0a2e269c52a80dd886242fa031c3d9003901162db805d0a2e0f4c53240138022004c00e85b70eb61b4c69d80f705520dc4022851302de1562022c0f9138a26d2009c0130b8200742db8011008a2a5c39a86ed0d9213b42734045803a0f4c008801d00260ecc3698d3b01ee0c1c10b40138022007402283d3002616dc02ec9c5189e15344da8df114f90116008801d07a6004c2db85791fde1bb439a89b5027e03e200ec045003a017400883df064e11bc7bc846914fd011600e85c10022168406e806309d6122486f804480c711bc22d89ad08d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d6a0c2c2490a32271450e41599eb610720a8c2c508c9025e0d28185012e05ac4df815115da08643768af50b6a102a0a8c151012e016c0e18d8303bd0546577858b0a121bb4364809702d626fc0e181dd0356054461b815915d9054656582ed02a1077628486ed0cc2025c0b58d0b137d025e4df8f4315e6025c0ee8aed0566086639a8af483bb070c7a18af3137e42bc2268aef0356162c2354097937e070c3bf81dd15da0afc04b41dd9e862bcc07b89bf0386195414e8aca809f013c66a41c3830a070c02d816b20b237944df41c383860774104c1ab05d907764df8cd115e607741048aef0b16168c3768661051e03dc0e189bf19a22bcc0ee820915de162c2d186ed15e2344c29a8aca8413334457981dd09ba1bb433089bf19a22bcc0e184b505da06ac0d2859d051209d413d8d4b1972077e57a8acb0c1a2bc20d2ccd1034907760c28abd087a21940ee85a1034907760e182ed03560fac2c1877f0b3e436405d81dd0b92322c0cf904f137e09d417c8289029a111c1a386f71d762bba0eec2e121aa167c1f580e3219e029c014828303321d541b341c38efe070c1048af300220864432825320b208e42c28481003200a414180a721b243540ef81dd080643aa129c20915e6137437682bd15da094c4df42bd937e070c07b81011a3205aa159c6ed04a7056468f421982fe2aaa104c197157a2bb44df81c311da2bbc104848112f612b47d487ee841312b40b5830d02021fba0e1cabd15da26fc4768acb0a360c2c57a81b9099a0e0c2da857b06ae0dda0d2c01115e506166688af282b306e4476415189762bb2094c2bb02a1028e1c380a281d7334407541218b560acc16e40eb908603ac0d2883e81d709244218831108a14bc104409d8a0e0922049cff914560c544ed90ef138d00ee1e985830a4200ec1c28645000a0f340904077a0e20b7a024c52f07421c4c6d1403b89f200ec03b82ba8077012429083d31bde024c03b803b0be6375c75a80eb0252027472240eb863a22da04eccf90211024e03b83d305da024c0e082bb1c4a0564722810701d60af2049c2ed00ee10d41e982ed07b2024c7bb86d31ea5024e1ec85f300ee0f4c290803b00220ed4254847d060a0bec77e86e0811341cc14a407787a60f6429085f3007612a423e804900ee0844049813280ef0f6401d84b7096a18ec6c4404987b200ec1e985210b0617cc10c82951f4a15ac2b98565009233e431f403b8a42160c01d856b0442129a01dc3dd07a601dc04483d9201214842c18295013a00ec16484a681130f74248849302fa0f4c29085830be612940c2407787a6402429085830112005404280a907b201dc0e1800504a600ec25341c3802a00940e182ec863f145c27e4315849214bc5154185800a138c0c282de860b11f4230836b20c2209a178c351160108f64fc8a2b047a284216ac51f06e90b360d580e0857b130c73e4291822a240a12cc5831b9107a60f48e9484ab24e446388bd03762382046c08d125e26640d98a228483125c0be423d857a09220d2c0110b4220c415d81a51d223a3441e83e90a4a211439a86f708ae082429680d3105e0b3c64b8eb104c641c412c41a5849206ac0d2883d0a2a12bc6938844834b168415d8d551aae0044418871b108a06942968209823220ba0d2cf7700aa12d408b859d01a613d427b81c305ee06941fb847082d705ac2f784d502d72b5c4ff8b27179a2f3c02d8bd1138a367427f8119859e16c208ac1871251039628c81f504fe0b52064c1190192167c0f682aa8193046474a82910342021c044807b010a022c70a8dd71d423ad473e80c90482082472e8eb902d6039408a4209816e02d408c83ab0a750466176834d0332082426d834509c20a4411e808701163ad47598e7d05e21a5c78981191cb908f62c18209096a0bb40cc84e103420294827818b1eed082617681e511ae02d40cc831519d20bb40f28f59213506960d28c9e8003008c014800083d3386475c41a186be33a41ae8d2e82470f4c0704051984e0142078cc9d1936177a06cc2650366170410486ec819b40c47534067837e07040d0405b86ca0e9c06c805b07520f7c623806680b7036402d80110bd9016e16680d907be07a4168836504ee048c1d3839708424304078826304aa14b4066805a82472e3c2308f230b7a1bfa078cb8f0a4e03641ef861f01e206ac698848681b30b3479185bd171e118406c86ff0bda1cd437b84570246108486081e920fe0e9a091cb8f1e46048c1d485bd08c2036437f85ed047a0d92091cf230b7a2e3c3e4858300ce0c142438f77096a0b147b8832b02460692182cf230b7a2e3c23080d90dfe17b4166852f060a16c211ed0ad074d082622f86611da5036606c80050841036610482c8811f15ac6a7852921ba084418f839d0b9608f403b80d9015e023c118423d872a00ee001803b1f8602920e7cb4d039e061c60441cf847a266c0e78bdb144a0f9460d851909b204421f2c5b51839073e4988c1d169a266c1328a25036615fc2da8f1f039e2a6c1f28bb689cb152c121423d847a2d3457f82cf183908f611e84e517b6289457f852d09ce197c84544e79db63fec85a813d02862fdc2ff848309ae3072272ca2515fe429c32f8ffb216a04f40a18cb517ed08f629285f30a8a2bfc0048b4d183a098c64b8687047a2fdc33a8143211a) (ReplayFast.packedGroup 6 0x166c015402f86260c84002802f07460dca017c02d07d627dc31480050bb203542ec8235040e02bc08f402d804a0c841f589f70b0a18742cd85970b0e18a40878fb3002600a4190830700220bcc015c1cf1a4636ec0eb82b501263ab40b7830301fa0bc2014c01305b5009600986290b7a172431c8fb300c1004e1f5859f009e02a40098025005215ac2d682808053004c2c2804f0152009400780290b3e0fac0b140298c721b642e48c8b04ce1922007c0250b0a0fac2cf804f0152004c014802b10fe003a015c02d05e900a61f5804f0b0a00a439b8013015200ac24081d50152004c01285ad0db100ae01485850b3e004c1f5819f01523d240e44029a1b217241f58347069207e4012802900ea003a014cc230b7a00a439283eb0ad60094027859f06120a02014c3eb002617247a48025016a1b4a012c0130152013c1f590d921aa0f040128029068e00ac2de85c907f6308c39281f91f3e0e7410a402ba1b20d1c2cf83eb0b0a067c613876903b60532014d0d521b20f042c280a7042617246504025a1aa43641e080130152013c2cf83eb0b0a18a4626834305ea15ac1fd8c2300e60a02009c0a9009e167c00283eb0b0a00a4009804b005e313401589f7004a110c29280d500a2069a025c0130052013c2cf800507d6161436c81f9020a17642e481b101aa083c0d381f6805f004c01490d9015218242f180c505ee07dc115802e80270fac314852b1a1a18841948012804b009404283330a6615da014c02900560fac02581f9219e02d2028c59f000a171c2de821d01aa3ecc1008f3f0005012e014802b0c52167c00283eb0b0a17642e48050805718a4054804f0b3e00141f585850d9a03d436c82d30bb21724191831d0362086c04c402980960fac310804b0da600ac014404b8a4a00140948019009608d2094c0a9009e167c1f585850252322c0ae8191034612fc22c84248323013c0948c8b00560aec3fa415d809e04a42cf8585041d04a600983eb0b9207e2009c005036202a4027859f07d6109435d82f70782419c19880130b7a0fec611822d04ae1c940bc819080270fac2c280790025038e02980b480a3014410e40a9809e02a464580bb009e02a464584b907d600ac2cf86df06421c1422e80e3202202cc221820481c71b7c071804f0152322c25c8529005600140d884430575038e02780a907d609642cf858504b502a62e4856b011e16f402783eb05a607e47d9800303121aec1fd8073946e3e7a015c04f0b3e0fac2c280a90056073403982b1055617140d180e2805702a436683eb219e00ac05ac079020d02a62cf8d7c813312fc17a805180320fe2015c59f0055013e2b9804f03c2014202acb21169e2d4c1808f1c80a3013c14282830ade167c00283eb0b0a343436c81f900a2176410e404f809e0a0c1428055010a00bc2b782f9005a0c5c00285b3013101560278285050615bc00280550da6041c21c80a9016a316c1cf870680ab0a142b7805505f202cc61d839280ab0a0c0028cd50392013e141800500aa013a07ac3130db100ae6be863880530384052401780f200ac00b80230052160c26780f481df0a14014859f025243ca03cc07902ba167c01483f7189a0a1407785ab025103be2cf82850c6e1b02052c269048d01e60ae802b01de06f42f1859f0b0a42f42408353002e01e40528197057502961fb828507fe029422c40ef8b06057400b8079050a008c014859f02120c9c85e80ef01760eec20683fb20f105760158023005207dc18e8f2503d6057400b802300520c34047865a863b167c1ac90bc82bb00ac00b815d06950c362c1831906790a7614e80a2840b12d40e082bb08b5062e2cf8583068a08141d584b51f9a00040c980c903160a840598c851f22109a184c4c900a603ba182c46103f2016a17dcf7900b50b7637e809682570e04172844702550a7619b8096844f34ac12440d781ae219c01d822681af21ac0758011053a035c28a8868844f0b7404b40d790d621b42c485b501ae089c0348096853b0a7442f40d781d6218c234802101ee346406b42e1895a153c0dc8c5885bb061c42d410f87da19c408742bd8afe199427e838104c606ac224862304590ade23184851fed0ace28a841c8003005c0004073856201ca13dc0ed0cb9064e25e819282e715ec0b9420f87ea083a102c2b70409094e2de849d212508e666881de843315e424741f58076039a0efc8cd120e242439a88f701f223a20eec0f9161106fe5c68b7d14522daa0d2ca291571039e55f89e5034a2c3c0bf888503b229745c28b0f09121c5c0d28cc7090624142f7818716ea12a40cb847716fe039c5b741a5970a2e0c6248d99035603dc0708d190c9505662978cb682af40ec548414180b60fc40b540a38492028c4f8851703ba286c2db81591439028e0ee8a1b0022028c12481a5142e050486a8483143a0c241a041418b3a286c4f181850eb2016c0b58cd902ae137450a86ed0b0612d47bb8e910d0a353c1838319037e05046c241dd834a3b22051c24903ba285428a84af143a16dc6688a1b0e6a349c37681ab014627c43148d7083bb069450b81850eb200f41fb8c4c834b334450d8a1d13a609242978119012d06160c28cd1143506164a08249012e07d450e81850b12016c7c481a5142a1be428482970cde1bb20d2c941030a016c7c483ed0792)) (q (ReplayFast.packedGroup 6 0x145c60f4093839e1e3440a880d0ebe035c3d9404380b60084049804280ef3d5403b4093803a1bb433a86610512092404989d70a5e13fc82689c281af163c0ac40d181a20a42069c9130a2e24ca068c1cf02ae07440c38a5081273c34051848513a204644de4043803a1bb43308f3d066e010a02bcda3198e0ec4168827708ae111c30382e71d3a3c9c068816900ad02462dc862e80eb06ec048401799a22cbc59880170356273c6248aa6802f005c1768b28802f005c5988b2d19a22cbc2bc85b500ea016c5958ebb1bbe1bb203ac8f900762ca403a81b9139d01d627c8b2f0126291400e86ed0d9200ec03a8b28812713e4597803b1652005c5958229139d005e0cb8b2f002e00ec59489cf165a004400e86ed0d92034c69540759a562cb200bcb2d166216d44e7805b154e005c597841d189214540d58074802f273c02d82d70bde1e74553809312ba035c27e85170a2a2c5c59481511eee3a4400b8c6c81af273c0d58e911a39034e0dc88f88127146427e81ab037601d67488b2880e3148414a803b032a0ee2032d0bf158d008600e86ed0af20df44e285b90041007603283d3012601d439a807100ca137400e80d312d6035c5b08b8b02e62daa06bc43117322f841df80e881a700ec0098d3b0396038203ac0650076137439a80e708622f5c3698d3b21b20f4c03a409387b20192038c5090b161cd4032803b1826151c1e9809280cb137428485470e6a15e4032801300e21d6c17681ab01ae10dc0c28993175a3d7c06982d481af01c403285090b16137439a80eb181610ec06b40eb80ca01c417681ab0eb6004c28485470e6a15e40c5817716c227ac27880d305aa25ca06bc8b5170e202415f407180ca004c26e85090b161cd4038843701ae099c4ce803f1825035e073803f12e501c6602803f1325019626e85090b16161c39a85a11fc6085c217818b068a31340c9842700ca157c2b683f3048a3e44059812500e204cc1b083d105f903562c2819f203e071c0fe40d39e56114c75f8288818b08642a385511fe5015e02b814a816b356c0f1409987e60962048c51d18ed00860108f4317fd020e0108cd117fd008650980211316020c1778bf28107020c5b9809101422f1c0d68091083e2a240418b73051e111c37b85090b16338c0c58bf881230084800898a804300845f98099178e28a404840a1820228a414782a5130d0266041802516e5008629b8021083e2f1c0098a888107020c4918cd117fe137437686c901322fcc50981b91a562ff204ccb3b0076061c5f6408399a22ffc2188437178e2fb43698d3b142603dc183808300220e6c009898a812300ec5f6408380762fca010ccd107fa2f1c509810102762ffc3d582a5004214242df840b0dd902062cd8ca680ff21f445d80d7104203ac1678279072e20b415d807f01d6228c052810909be00ec45b8515116501fe02880a480fb16d4192407b93f202444a34069830e028a02bc07b00d202d43e7807f0dda122c02b807d0fb501fe05a80d30131015e03d8069016a1f3c28d807f01021b2433a8057060e13142aa82c70f0d015e35b80830e0a015a041c069016a1f3c03f808307c20fb43f5846708a1015e03d8069016a1f3c04c8011007e1fcc3a08057014102d6034807b01320b34062406980f60264008807f010602d434786d70db6114c24684150e6a142463f83071a1a03543f0866900d2338a06ac0830102016c28740b5813202d437680d38e6a203a05ac67501a9028600987da80f702d403d87ff0076061c3f9407b813201ec36b84530e6a142426e88030b161a4c06980991b061d6c3e184310fc101ee04c80b501e61a4c03f808100f6034c401873501421bb2069c099002212d47488117010602047cd846d1d4501ee04c80f30d2601fc040807b0a92155428486ed0cc219d40698e9103560b1c144874681a702d40408803209a1e0203dc09901e61a4c04180810a2214b403d88031a7202d403f8081014319d4373878080f7148c04c801100f612d47488f7701420224069830c81e702d404180811abe200c01d81870ff901f6041807d0a361bc206ac249191a1e1a062cd2b0e021a3a05ac74b010201fc05a8d630ee902d60d5874b05da1e940dc872e815b15ec1544099813217bc26a80998f6202640c387f6813300ec400880b0d1e1b742248098815305e46a840a181421fa204cc78b191a1d72049c0e1035615245dc851b067100fe28e82ef013206d4049803f060e06ac04980e11a1a134461585bb11910266177851d05b2024e23780a280d70b74051405180760f4c017c013056a0144012802f1efe01ac009800500c20a4a035c02500a2004c1f58093013200442508f93180637fc03581ce813301d464a402f80a200bc01280131a7600b40818f790126012c6018dff015a053c1858e1102a639e2049c011009d01d617b8f7c80a3004c15a86d9004a0fac017805100ea009436c85e30df2053c1754075818201ce21381ff0845014637c86d31e3200941db404f81e62c4a017ca3721f61b62014c411138d00960028025052600bc02580290149012e0098010805f00a400985970f6d00b600880a4805300a431c85cf00261354015c011056a075c16d8eb08053043c31483d91f6600bc016802906420c1c1f589f7004a004c00285850056069c29280d4805708cc07085870b2e) (ReplayFast.packedGroup 6 0x3332037c007034501b600385de80c7001c2bb405d83a63f9c12a40578dda198402a4049800e15c41ea4041830e005a01cc31b065a063a010c06d0076008401c8cd117e100e6036805d007200840208a1111a242ac4d58197010628340248248808300840208cd11241010601080410372015c036808307a616d45fd82f3022212bc5e280ab05c901062bd805d00ae00e403690ab032e020c2da8063150601041e9820c80c7020c2da806d007242ac02b82e119020f4c1b8405d8042334459c4057804233440468bf10a2a2fea01cc02100de01b427c807e8043008402b808300220074031808d01f2024c02e8bef013200e2049c0210022018c00e8057010603e400e86ed010616d42058ad480c7008402b806d002e42fc05084310356002c1e780e0804301b4049805700c601b400880210a360f4c4f7405780da015c008801d0dda026407081ab013604b44f7851b05b1026e33086c91a3e0a2407b8555067e058204cc3d300d9015e036809300da0f4c008801d0dda198403680e103560cdc02b40938076282a037c17f010601bc4e880fb011a2cd439d88fa80df01b4037811b0241023601d806c80df05fc59c406d99a2289c0368b3316722744514801700222cdc00e86ed0572004c4af406d830e028c5f58011003a020c07c809680af00ec5714053804a002a01cc9c50a2e2b22004caeb176634ac5de4007a21635542ea85d70b9a174c07880070b0a04bc0844007a1da314c02983c1000e0d3400485d50b9a174c1ed83d906b215146c980930072356469e8cb3019e015c09385e900dd00e60048d470072175402983c1000e0f6c1ec80090ba617342a28093069a033c02b808d00d9024e12f80a8811b184c04680090ba6173404d8544811b18042b0855b055e170c2c082b51a99001e2ad8d930abe314c003842480af07bc0f88d1b106e340a029c55b0abe108a003c5d50bae17342e9800b00ae0234029800701e102362c1858506b217d202bc3551ae9002602b80090226160415a8583038a33c41f3825505c602341688d4c80af158402b8251049e0ab202bc0091329013e16784850702042c12182b70892153404e82c080830df41c0870f00ad002e66880410016013c0fa80930af205c4008801d0dda1bdc1be851517162c442448ac0812705c412481f5056627aa027c041001605c42e0804f01ce004400e86ed0126092404c857d13c102662e8801c8127010402780b501cd013e01d800b801603fc02080c101ce002c02d80c9009e004c105404f8182039c005805b0082024c00e86ed0cc203340fd80991a2603dc027828e819b03fc00540c98412107a049c0110081002e02080c101ce15e40b8802b003a1bb4330837d0192145c04982ed156e002c4ef40938eb60db4020801d0dda19840df8093214e0772064c249158203161048336818301042bc817100220074376845301820dd40ba85150492102c0098b668183010407f80b5a15a077a04cc46f12d9024e0d281c2809f06cc0ef404193d22c4c0208971047206cc5c68265036e2b0a020c04f008227a45c480e70a2a004c5b48ac304f205c46f8404f8076013a044c3ef049102162bc837d0b7e16dc0628248810316ec2a885b719ae1ed4145407780c63f3c1be40658af20df40628fce804703840d5801d0dda1b240118227080d008e07081ab003a1bb43308337051e008c03240678b7242ea02ac1670539011e01d8114808719842dd83370ab900f62d08027804e00ec01585790026010a013c02b007600f47458013004d00f601d802b00263a2c01e8d64804f00ec02d80d301d2009c02a80471d2206ac0c380ea80ab2c0428b8ad0808f073c2c782cf008e098c64b87510d0e0a8c33090a6808f00147b8852900ee00147b8803b0a52011c057862b05be06840664047840e078c16f80db1d4d00f67fc803b00b614a401e80268087016c843801d05da1bb40d5866106fa0a7402182490a2e37aa021c337051e1ed41d28517085a019201ecd9f018e00b616780050579009e8438b0501ae08945f140019ee214a40168001016602fc0608179092e36540018cd1004e00440eb82b51d61009e2c18433055a12d40f140238a2e1ed2000c02d0076000425a834f093216f404c400185da00140168f710a5206ac0e08cd10002008c0138085012602d422582ad002100060168f7119a2000401e903120e20ab2000c1c1000a00b47b88529007a000417f81e30a061714057835b05be0f441a54001807600f42cf8005005a14a42c182ad071a3d547cb872505be019c16283d10c76000201ec03b007900b6002802c807b0044068402d8a5215cc04481e1052a15d47b8803b005a021c0118027011602cc05b82870932004c32c832f04f6334406481a102660aea016c5290ae60a540d5808903c209d4241803b19a200b415a81ed0026063c18c82a11a8618546c8819b010203cc16f826304de010c0be853b051a00f2021cd43090612541e2803d8086073c02a84051d3608f40db82f0805b00b429485730112078414a856f1ee200f4143815105f2043402382a702f23e5c03b4047808e04c201ec0ed026900b666882bb005a00f406481a101da004416d81d7023a01fa016c03b005a0aec00983891d6d03ce13890fb046103ae04b8c0d063e2eaa074cb210a2e2d3a068c1e5056a034474a40d7977e))) (q (q (ReplayFast.packedGroup 6 0x3dc03285c1197203a414b810906c6142c36b8f2b0dfa03ca042c07d01d203e4079824d001d0196237806480df061c037406d8196003a026c30b0015011607f82e4807b0114007807d007a0342023c27904ee013200bc047002d015609e81ae804701f40868335004500f61268084801f003c01e80510119003e04c800f07a60452007c09900da02fc08a84750132036c01d807d015a11141eb800e807b026408a8055049200f404c82cf022200840488cbf014102360468187013104560c3808c822700ec03e411180aa024401e8099059e050c05082488013002487a407d801201f205cc0090171011e0048046821f0024745407b801201ea03fc00900fd04360048dfe8053002401440a580120292085c0090629042600481ce81ff002425940fd801209b207dc009030103e6004842881eb00240b240f380123da2078c009103903ae0048d2281d3002448e40e780120a62070c009054500c6004803080b3002402c4037801200da063c009018d0376004905681b700247fc40d980123ef206bc0091f15034e00484a081a300243af40cf80121fe2066c0090fbd03260048ab2818b00244be40c1801227e205fc009177502f600489da816b00244e340ab801226ca054c009140902660048b4e812300245ef408d80123032044c009126d02160048738810300244c2407780122642037c00912cd01b6004899e80d700243a2406780122efa032c0091821017e0048aa080af00245f1405580122c02029c00915a101360048a3c8097002456e404580121e32021c0091455010600488f2807f00244a3403d8012307a00ec00911b1005e00489028023002448c400f801224ca006c2cb003d0026006803f01463cf402f8009001a0044007803d003a00fc05180410eb6000437686b7030e005c1c8804c8083092428c80a8807f0024007803d0eb600fc00680971452010201fc009001a003c01e8011003a1bb43308337035630dc00590a70082050201ec011003a1bb4330803d06d203144a24023802e061c0b5400f80220074376800d001215e400782ed0356010c1ab801d010a1bb2007c011003a1bb42bc800f210e0df2007c009001a004400e86ed0cc2016c68980f708de01aa006c03b001300340118009001e0042006c023001a00244e28979090200fc7d4800912f208fc39a86ed0cc20a3c1e98166807f061c1e54023801a00fc23784690042008c39a86ed0cc2003400480df00a9008e06f8c04801f0074229803f02b615e41e38374801b008c02b8009001a11cc4e2800f07b20112006c03f17ae1cd44e2800d1401011602d803f0715008e0048023007e0a6c28c808880470f4c4bc400d807e260406c80168013002401f804b17ae003c1ec800c801f00fc00580dd1445003601f8c05001e003421b8052801b00fc0078c0502b616bc12e86290019003e01f822e801b003c0084009800a1494006809b024606ac1e987350dda1b2401f836f00120192006c03f001a1cd437686750cc2025c05180451679003600887350dd63b6c01182cb1e8e120c006804d99920082011c00d004211bc4e280130e6a01dc011837906f6019c046800507460fcc2cf85bd0a4a0ab4818806f097e0134120823a80cf14942de8005138a004c011847b00da0fcc2cf8283050a019c0a480bf0132150c0264077807e10b419d8a0101f22b62033c9c500261cd437a84170046019c45c400d9ae6003401f80130495019e24184a2801300fc20380091892113c57b400d885a1a8c37686b70d0a003202bc05700ce00fc14f406780ce004400e86ed0cc2015c062818711cd019e02b81871195015e02b8011003a1bb433080670146031404b40678076015e01f892507a600fc46a8011003a1bb44878535125500fe00880770022019c00e86ed0d92015c0d58d2b007e2e541e1801d0dda00fc2bc851b0e3a02aa033c01d0dda015c0d586c91a56092400e86ed03560f0c205405781c200fe008803f0026019c05a80570022007437686610dee00fc0098081081602445f040b58022007411b86ec81232b6c244801680ef004c01f406787a6016a02bc0770022007437686c90492145463f830700ae0bec0334057803a114c02b802080ef024400882490a2a00fc295809b00ed0246002803e80ef00743768579002601da02bc5790122028a01fc057093600fc0548011003a1bb433080b5066e015c0c388be816b015c24d803f030e2542033c57906fa271466540578982004400e86f700ae019c11f85150a3a13041e589a109122562033c0b50592004400e86ed017a15e403340bd8b7a024a033c067004102d6008801d0dda1984364845301c206ac1e180bd0a36131c2668555061e0a2405a847f18d224fa05ac51b0af202d205ec01101c206ac1e1801d0dda198436484c1017a131c3868555051224f44fa8c690b3a04b40c1847e817b14742f8840080af13040088057003902d618380bd0faa0082055c47f06f902a60c3893a80fb2d2460180a900fa3062054cc03015600840548c18815730640558c02815311040548af880fb24b46dd8997096201f41e98bb0815724b45108af905d2418c4cb85250442026a054c02116920b3c0a1805117aa2884050c101075d025600c809502bd001e003841a813b001c20c409b800e0e1204cc0070a79024e00387f0811b001c6424083800e) (ReplayFast.packedGroup 5 0x8421c4033803e003405d83eb0b3e018c13a80db01ee01643ad801300420be40f381ab01b2074c087402184fa3c3c068401f801a0fac21f86df21f21724010801f21aa436408183c106860214059813e803f0fac006843f03161b7c0778106801b00342e784d5001a004c2e4859f07d60354006801f08aa435200fc00d0902004c00f8c75013e1b6200fc01301fe00342408013006e01f401085b908c2007c01f81d3044601a200fcdbb003e16e40298041064a032200fc037028637e427e807a801b1b34006863903b2038a006c05900fa1b3400983eb01b6011401a863921aa4364082830709060bdc01e8033001a425c265806b003d00f63668013038a04bc07f8145007a019201ac6cd01c634ec03f80db00b2004c03e83eb01f6132c01a400d81b636ec0688043001a0222022c0db00fa18e409b8109095a0c1c0098629006e01640224089812200fc2f2854d011a003a025c1010095017e02f82e1011102562b886ba808f15fc0238634812701646cf40838202010a040c3bd01050046054808103660042030c3bb00c1023603e84af0a2a36ec17281a9017101a62bd812a80cf030406280670b6a01d200bccd1002d0076011808d018201a401f80590076010c03e85b5015a11141eb801c811b0f4c034400b8856002a042c4410931020e2208cae804311e4010405587e60082028c5bd0041013e0e08094809315b4024402b99a200aa014ca390931008e05a80290a4a003c085810900b2013c010808d009e00842de80851b76010c2da80911e9a3fec1bb83ad06fa1c3c03e84af017a0b3c29280a3000a0fcc01180510a9a164482680ab03e6020c13090e480a302f402182cf012216d40428dbb06fa1c3c1ba86ab00fa3ce4269827f0156004c054849f19ea02640054023817a010c167800500521494042807d0122152c2ab8f3905864134241813d03e6141c45c85ff018203c40118db7071d013e04880430b6a02146dd8377070602f41678051014613940274051800a00a429680851b7601f402880a907c60154049826b018101562b18c83001500a605e80851b76010c02a80b5059e16d404880591e9a05b40148d8680ab003c05e80851b7601f402185b5012202d4167805906fa3d34649816d0e1e3fec1b184d70a9a120c02a82c281330d140c48ebd0156120c2c887088123003c28a807d010b00ec0874065813a029a013c02701d5016e01d810c80b3016402d80df08d2008202cc06500b6044c04281b500b211cc040405980b2039c02d852b011b001404d4085810a11cc02580dd015205542d2408588e6015a032c4730021016e04280d701a6016c00783ed0dc6)) (q (ReplayFast.packedGroup 4 0x61c063400d8106015a003c01d0179000e0038cd100b2000c03e8d0d060e01b2003ccd10006004c017807d00b2019c0268cd1000601b403e400380061b6400186cd0b9e004c68986d319a202941cc84cf00e204ca001ccd1000600ec05240038036005431c831b0206004c6688003056a001c05b80c3016211c43ee827321ce3a9400b40078006334415a803b0036005431c831b0eb6004c1f58073001a007c0fb80af1eba06740cc82530032001c084853b03d1007e87381388037004c1cc401980060fac64a80610bb9005600980bb081e1764108401399a2000c1f58629004a005421f83210dbe1fec22690af060a03dc25581ab0212036406d8047002500561f58c4d19a204240018629004a00dc03e80ff00b2005402f85b500d2088c02e401581fe01f42568629006e087c0214013801e02ac01f8043016a042c072400d810e022c006400399a2000a006c0b30051000e00680030032005400d832d19ba05340524003803e00342cf801307d600840768079000612d432d82028007008400180ee8043041c001c01f0206000a00fc01f001a02ec00986d905a600e407e8c2e80070fac00f800d21b243541e0875b0042172402883fb010207e400181471eaa439a010c00d01b603dc00f80bb00b21d6c009859f07d6018c13a82830066) (q (ReplayFast.packedGroup 3 0x1c7b882c5000a0244027851300560004005870f0cc200240d581b11d2206348658311031e35dc2fd838d0559002e003802b00763dc41628005009e023c008800b012e061c0644011819a015c06e818f0092096408480e1100d002e0038091007600040158f71000a013c080801100161aec06780488023024413c8007000200ac16285c102f630fc02a83070dc23ddc31d4009866e012c1474007800e002400980590076036c008800f0a3200560378076802315fc001837f1e1e074c2098557035600441d984088027016407f80db0062074a004c00700b2000c07a800d0b6a002403a807c8013001c001803b0012) (ReplayFast.packedGroup 2 0xcd10006001405e80010192031c0494005800e061c06d8d430046149402c8001000a024c016800c800b036c02c80010096025c1ba803b1e5601f414781b90081000600280090a3e000401b803b00290026000800500b600da002c0270003000403e8515001d00060038005191e00ac0008094800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29267 : (runProg 6 (evenMask 217) (s29267,get4 s29267 0) p29267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h52 h64 h75 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4687,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1050,(R Z5376 u90 90),Z1050,Z1050⟩,⟨Z2149,(R Z5839 u117 117),Z2149,Z2149⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4839,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1253 57),Z5482,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2391 126),Z6116,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,Z7370,Z3610,Z3610⟩⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u65 Z1700 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2726,Z6392,Z2726,Z2726⟩,Z3875⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5271,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1921 u117 117),(R Z5694 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6646 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4766 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,(R Z5406 u90 90),Z1110,Z1110⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z5878,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3386,(R (R Z7043 u28 28) u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z303 7),(R Z4864 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1369,(R Z5508 u127 127),Z1369,Z1369⟩,⟨(R u16 Z2467 16),(R Z6172 u75 75),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3675,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z550,(R Z5170 u84 84),Z550,Z550⟩,⟨Z1752,(R Z5606 u96 96),Z1752,Z1752⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6452,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4006⟩,⟨⟨(R u65 Z849 65),(R (R Z5309 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,Z5730,Z1968,Z1968⟩,⟨Z3071,(R (R Z6710 u52 52) u116 116),Z3071,Z3071⟩,(R Z4442 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4795 u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5431 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z5984,Z2295,Z2295⟩,⟨Z3491,(R Z7130 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z331 71),(R Z5066 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1469 u30 30),(R (R Z5528 u93 93) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2560,(R (R (R Z6228 u52 52) u75 75) u116 116),Z2560,Z2560⟩,⟨Z3756,(R (R Z7801 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u14 Z606 14),(R Z5201 u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1791 u43 43),(R (R Z5634 u96 96) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6512,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4239 u117 117)⟩,⟨⟨Z909,(R (R Z5334 u90 90) u93 93),Z909,Z909⟩,⟨(R u71 Z2021 71),Z5761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R (R Z6760 u75 75) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4816 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1177,Z5452,Z1177,Z1177⟩,⟨Z2348,Z6052,Z2348,Z2348⟩,⟨Z3564,(R (R (R Z7276 u52 52) u75 75) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z389 1),(R Z5096 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5559 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2632,Z6284,Z2632,Z2632⟩,Z3830⟩,⟨⟨Z705,(R Z5240 u96 96),Z705,Z705⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5662 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2953 121),(R Z6586 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4312 u90 90) u127 127)⟩,⟨⟨(R Z964 u84 84),(R Z5353 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2083,(R (R Z5785 u117 117) u127 127),Z2083,Z2083⟩,⟨Z3229,(R (R Z6867 u52 52) u116 116),Z3229,Z3229⟩,(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4708 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R Z5390 u90 90),Z1076,Z1076⟩,⟨Z2161,Z5845,Z2161,Z2161⟩,⟨Z3341,(R Z6967 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4847,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5487 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2417,(R Z6131 u28 28),Z2417,Z2417⟩,⟨Z3616,(R Z7394 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5137 u84 84) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1723,(R Z5588 u96 96),Z1723,Z1723⟩,⟨Z2738,Z6400,Z2738,Z2738⟩,Z3879⟩,⟨⟨(R u16 Z775 16),(R Z5288 u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1931,(R Z5703 u117 117),Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R Z6660 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1119,Z1119⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5910,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z318 71),Z4881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1390 u75 75),(R (R Z5513 u93 93) u96 96),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6188 u75 75),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3708,(R (R Z7716 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u16 Z557 16),(R Z5176 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1756,(R Z5611 u96 96),Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6468,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4030⟩,⟨⟨(R u65 Z856 65),(R Z5317 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z5734 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6715,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4800 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z5436 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,Z5996,Z2313,Z2313⟩,⟨Z3505,(R Z7148 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5534 u93 93),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R Z2584 u52 52),Z6248,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3776,(R Z7827 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5207 u90 90) u127 127),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u107 Z1808 107),(R Z5641 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2939 57),(R (R Z6528 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5768,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 Z3198 126),(R (R Z6777 u52 52) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4516⟩⟩,⟨⟨⟨Z162,(R (R Z4822 u93 93) u117 117),Z162,Z162⟩,⟨(R Z1205 u56 56),Z5457,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6068,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3570,(R Z7322 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5103 u84 84) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1659,(R Z5564 u93 93),Z1659,Z1659⟩,⟨(R Z2637 u52 52),Z6352,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3854⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5247,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1876,Z5670,Z1876,Z1876⟩,⟨(R u121 Z2957 121),(R (R Z6596 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4326⟩,⟨⟨Z969,(R Z5361 u90 90),Z969,Z969⟩,⟨(R Z2105 u43 43),(R Z5819 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3233 u64 64),(R (R Z6883 u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4720 u117 117) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5395 u90 90),Z1082,Z1082⟩,⟨(R Z2183 u108 108),(R Z5852 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3355,(R Z6993 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z267 14),Z4852,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨(R u107 Z2432 107),Z6144,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3632,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z514,(R (R Z5144 u84 84) u117 117),Z514,Z514⟩,⟨Z1735,(R (R Z5594 u96 96) u117 117),Z1735,Z1735⟩,⟨Z2745,Z6420,Z2745,Z2745⟩,Z3883⟩,⟨⟨(R u1 Z817 1),Z5296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R u57 Z3031 57),Z6672,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4786 u90 90) u96 96),Z35,Z35⟩,⟨Z1126,(R Z5421 u93 93),Z1126,Z1126⟩,⟨Z2256,Z5950,Z2256,Z2256⟩,⟨Z3445,(R Z7097 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z322 71),(R Z4888 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1430,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1430,Z1430⟩,⟨(R u57 Z2518 57),(R Z6200 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5185 u84 84),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1761,(R (R Z5616 u96 96) u127 127),Z1761,Z1761⟩,⟨Z2837,Z6484,Z2837,Z2837⟩,(R Z4142 u84 84)⟩,⟨⟨Z873,(R Z5322 u90 90),Z873,Z873⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6738 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4805,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5441 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2320,Z6020,Z2320,Z2320⟩,⟨Z3528,(R Z7169 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5080 u84 84) u90 90),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1560,(R Z5540 u93 93),Z1560,Z1560⟩,⟨(R Z2607 u116 116),Z6260,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3783,(R (R Z7842 u52 52) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5222 u93 93) u96 96),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1822,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1822,Z1822⟩,⟨(R u57 Z2944 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4274 u90 90)⟩,⟨⟨Z926,(R (R Z5344 u90 90) u96 96),Z926,Z926⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5773 u127 127),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 Z3203 126),(R (R Z6837 u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨Z182,(R Z4827 u96 96),Z182,Z182⟩,⟨(R u120 Z1224 120),Z5465,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2365 62),Z6080,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3579,(R Z7339 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1672 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,(R Z6362 u28 28),Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u7 Z722 7),Z5256,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,Z5685,Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z6618,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4369 u93 93) u96 96)⟩,⟨⟨Z982,(R Z5366 u90 90),Z982,Z982⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),(R Z6897 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4752 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R (R Z5399 u90 90) u117 117),Z1104,Z1104⟩,⟨(R Z2188 u108 108),(R Z5862 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3375,(R (R Z7020 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z295 u78 78),Z4860,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1360,(R Z5499 u117 117),Z1360,Z1360⟩,⟨(R Z2451 u127 127),Z6160,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3649,(R (R Z7616 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z519 u43 43),(R Z5155 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1744,(R Z5600 u96 96),Z1744,Z1744⟩,⟨(R u62 Z2781 62),Z6440,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5302 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z5716 u127 127),Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R Z6700 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4791 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z5426 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2260,(R Z5964 u75 75),Z2260,Z2260⟩,⟨Z3458,(R Z7118 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4900 u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5522 u93 93),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u121 Z2542 121),(R (R Z6218 u75 75) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z5193 u90 90),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1768,(R Z5630 u96 96),Z1768,Z1768⟩,⟨(R u120 Z2858 120),(R Z6496 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4184 u84 84)⟩,⟨⟨Z879,(R (R Z5328 u90 90) u93 93),Z879,Z879⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5746 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6748 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4812 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z5446,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2344,Z6032,Z2344,Z2344⟩,⟨Z3546,(R (R Z7248 u28 28) u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5086 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1578,(R Z5545 u93 93),Z1578,Z1578⟩,⟨(R Z2612 u116 116),Z6272,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3806⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5231 u93 93) u117 117),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u104 Z1845 104),Z5656,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2948 57),Z6570,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4288 u90 90)⟩,⟨⟨Z942,(R (R (R Z5348 u90 90) u96 96) u117 117),Z942,Z942⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5779 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3207 126),(R (R Z6854 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4832 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u57 Z1242 57),(R Z5469 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),(R (R Z6096 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3594,(R Z7354 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z5117 u84 84) u96 96),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u65 Z1692 65),(R Z5575 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6376,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3866⟩,⟨⟨(R u71 Z751 71),Z5262,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,(R Z5689 u117 117),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6626,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4380 u93 93)⟩,⟨⟨Z1044,(R Z5371 u90 90),Z1044,Z1044⟩,⟨(R u121 Z2126 121),(R Z5831 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z6918,Z3320,Z3320⟩,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4691 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5378 u90 90) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,⟨Z3327,(R Z6928 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4842,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5483,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3613,Z7377,Z3613,Z3613⟩⟩,⟨⟨Z470,(R (R Z5125 u84 84) u96 96),Z470,Z470⟩,⟨(R u65 Z1701 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2729,(R (R Z6394 u52 52) u116 116),Z2729,Z2729⟩,Z3876⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5273 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R Z1922 u117 117),Z5696,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6648 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4768 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R Z5407 u90 90) u127 127),Z1113,Z1113⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5898,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3388,(R (R Z7049 u75 75) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z315 7),Z4866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1372,(R (R Z5509 u93 93) u96 96),Z1372,Z1372⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6178 u75 75),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3677,(R (R Z7676 u52 52) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z5171 u84 84) u127 127),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1753,(R (R Z5607 u96 96) u127 127),Z1753,Z1753⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6456 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4010⟩,⟨⟨(R u65 Z851 65),(R (R Z5314 u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,(R Z5731 u127 127),Z1975,Z1975⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6712 u52 52) u116 116),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4444 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4797 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5432 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2297,Z5988,Z2297,Z2297⟩,⟨Z3498,(R Z7131 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z332 71),(R Z5071 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1470 u30 30),(R Z5530 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2579,(R Z6232 u75 75),Z2579,Z2579⟩,⟨Z3759,(R Z7812 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u14 Z609 14),(R Z5202 u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u107 Z1793 107),(R Z5636 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6520 u108 108),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5335 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z6762 u52 52) u75 75) u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4818 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5453 u127 127),Z1182,Z1182⟩,⟨(R u62 Z2351 62),Z6056,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3566,(R (R (R (R Z7288 u52 52) u75 75) u108 108) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5098 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5560 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2633,(R (R Z6286 u52 52) u116 116),Z2633,Z2633⟩,Z3833⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5241 u96 96),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z6588 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4313 u93 93)⟩,⟨⟨(R Z966 u84 84),(R Z5356 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5788 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3230,(R Z6870 u108 108),Z3230,Z3230⟩,(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4715 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R Z5391 u90 90),Z1077,Z1077⟩,⟨Z2162,(R Z5846 u127 127),Z2162,Z2162⟩,⟨Z3351,(R Z6978 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4848 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5488,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2425,(R Z6132 u28 28),Z2425,Z2425⟩,⟨Z3619,Z7515,Z3619,Z3619⟩⟩,⟨⟨(R Z490 u90 90),(R Z5138 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1724,(R Z5590 u96 96),Z1724,Z1724⟩,⟨Z2740,Z6404,Z2740,Z2740⟩,Z3880⟩,⟨⟨(R u16 Z783 16),(R Z5291 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1934,(R (R Z5704 u117 117) u127 127),Z1934,Z1934⟩,⟨(R u57 Z3020 57),Z6664,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R (R Z5417 u90 90) u127 127),Z1123,Z1123⟩,⟨Z2253,Z5918,Z2253,Z2253⟩,⟨Z3427,(R Z7064 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z319 71),(R Z4882 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1391 u75 75),(R (R Z5514 u93 93) u96 96),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2507,(R Z6192 u75 75),Z2507,Z2507⟩,⟨Z3710,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u16 Z559 16),(R (R Z5179 u84 84) u117 117),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1757,(R Z5612 u96 96),Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6472,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4042⟩,⟨⟨Z864,(R Z5319 u90 90),Z864,Z864⟩,⟨(R u7 Z1993 7),Z5736,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6727 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4454 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5437 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2316,Z6004,Z2316,Z2316⟩,⟨Z3519,(R (R Z7156 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1553,(R Z5535 u93 93),Z1553,Z1553⟩,⟨Z2585,Z6252,Z2585,Z2585⟩,⟨Z3778,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5211,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1814,(R (R Z5642 u96 96) u127 127),Z1814,Z1814⟩,⟨(R u57 Z2940 57),Z6532,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R Z915 u90 90),(R (R Z5340 u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5769,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3199 126),(R Z6802 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4524⟩⟩,⟨⟨⟨Z163,(R Z4824 u93 93),Z163,Z163⟩,⟨(R Z1206 u56 56),Z5458,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2360 62),Z6070,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3572,Z7325,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5107 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R (R Z5565 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z6354,Z2651,Z2651⟩,Z3858⟩,⟨⟨(R u7 Z716 7),Z5248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R Z5671 u127 127),Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z6600,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4328⟩,⟨⟨Z971,(R (R Z5362 u90 90) u127 127),Z971,Z971⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5821,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3234 u64 64),Z6889,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4730 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1089,(R (R Z5396 u90 90) u127 127),Z1089,Z1089⟩,⟨(R Z2185 u108 108),(R Z5856 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3357,(R (R Z6997 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z270,Z4853,Z270,Z270⟩,⟨Z1352,(R Z5493 u127 127),Z1352,Z1352⟩,⟨(R u107 Z2434 107),Z6148,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3644,(R (R Z7586 u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R Z515 u43 43),(R Z5146 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1740,(R Z5596 u96 96),Z1740,Z1740⟩,⟨Z2772,Z6424,Z2772,Z2772⟩,Z3884⟩,⟨⟨(R u1 Z823 1),(R Z5297 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1950 u40 40),Z5712,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z3033 57),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4424 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4787 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z5423 u93 93),Z1127,Z1127⟩,⟨Z2257,Z5954,Z2257,Z2257⟩,⟨Z3451,(R Z7103 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z324 71),Z4892,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5519 u93 93) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2521 57),(R Z6202 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3726,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3726,Z3726⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R (R Z5188 u84 84) u117 117),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1762,(R Z5625 u96 96),Z1762,Z1762⟩,⟨Z2839,(R (R Z6486 u52 52) u116 116),Z2839,Z2839⟩,(R (R Z4173 u84 84) u117 117)⟩,⟨⟨Z875,(R Z5325 u90 90),Z875,Z875⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5742 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3124,Z6740,Z3124,Z3124⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4806,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R (R Z5442 u96 96) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2321,(R (R Z6022 u52 52) u116 116),Z2321,Z2321⟩,⟨Z3531,(R Z7181 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5081 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1564,(R (R Z5541 u93 93) u127 127),Z1564,Z1564⟩,⟨(R Z2608 u116 116),Z6262,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3789,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5224 u93 93),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1827,(R (R Z5652 u96 96) u127 127),Z1827,Z1827⟩,⟨(R u57 Z2945 57),(R Z6560 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4285 u90 90)⟩,⟨⟨Z938,(R (R Z5345 u90 90) u96 96),Z938,Z938⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5775 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 Z3204 126),(R Z6839 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4828 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5466,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6086 u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3589,(R Z7349 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5113 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1674 1),(R Z5570 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2659,Z6368,Z2659,Z2659⟩,Z3862⟩,⟨⟨(R u7 Z725 7),(R Z5257 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,(R Z5686 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2962 121),Z6620,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4370 u93 93) u96 96)⟩,⟨⟨Z1023,(R Z5367 u90 90),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5827 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6899 u52 52) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4757 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5401 u90 90),Z1105,Z1105⟩,⟨(R u107 Z2226 107),(R Z5864 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3382,(R Z7023 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z296,Z4861,Z296,Z296⟩,⟨(R Z1363 u28 28),Z5501,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R (R Z6162 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3656,(R (R Z7621 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z546,(R (R Z5156 u84 84) u127 127),Z546,Z546⟩,⟨Z1746,(R Z5601 u96 96),Z1746,Z1746⟩,⟨(R u62 Z2789 62),(R (R Z6442 u52 52) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3988 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1961 104),Z5725,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6702 u52 52) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4792 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2261,Z5968,Z2261,Z2261⟩,⟨Z3469,(R Z7124 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z328 71),(R Z4903 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5524 u93 93),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2547 121),(R (R Z6220 u75 75) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R (R Z7780 u52 52) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5195 u90 90) u96 96),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1787 u43 43),(R (R Z5631 u96 96) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6500,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4194⟩,⟨⟨Z882,(R (R Z5330 u90 90) u93 93),Z882,Z882⟩,⟨(R u71 Z2016 71),(R Z5748 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6754 u28 28) u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4813 u93 93) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z5447,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2345,(R Z6036 u75 75),Z2345,Z2345⟩,⟨Z3547,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5547 u93 93) u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2613,(R Z6277 u108 108),Z2613,Z2613⟩,Z3808⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z5236 u96 96),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1848,Z5657,Z1848,Z1848⟩,⟨(R u121 Z2949 121),Z6572,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4295 u90 90)⟩,⟨⟨Z943,(R (R Z5350 u90 90) u96 96),Z943,Z943⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5781,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3208 126),(R Z6859 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4834 u96 96) u117 117),Z194,Z194⟩,⟨(R u57 Z1244 57),Z5471,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2382 126),Z6100,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3595,(R (R Z7358 u28 28) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5119 u84 84) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u65 Z1694 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6378,Z2665,Z2665⟩,Z3868⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5264 u117 117),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1902,Z5691,Z1902,Z1902⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6628,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4392 u93 93)⟩,⟨⟨Z1046,(R (R Z5372 u90 90) u127 127),Z1046,Z1046⟩,⟨(R u121 Z2128 121),(R Z5833 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z6920,Z3321,Z3321⟩,(R Z4670 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4703,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5380 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2157,(R Z5842 u127 127),Z2157,Z2157⟩,⟨Z3333,(R Z6955 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4843,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5484 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z6124,Z2404,Z2404⟩,⟨Z3614,(R Z7379 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z481,(R Z5132 u84 84),Z481,Z481⟩,⟨(R u65 Z1704 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2731,(R (R Z6396 u52 52) u116 116),Z2731,Z2731⟩,Z3877⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5275,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R Z1923 u117 117),(R Z5697 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6652,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4771 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z5410 u90 90),Z1114,Z1114⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z5902,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3422,Z7056,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z316 7),(R Z4867 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1378,(R (R Z5510 u93 93) u96 96),Z1378,Z1378⟩,⟨(R u104 Z2482 104),(R Z6180 u75 75),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3706,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u16 Z553 16),(R Z5172 u84 84),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1754,(R Z5609 u96 96),Z1754,Z1754⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6460,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4022⟩,⟨⟨(R u65 Z853 65),(R Z5315 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6713,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4798 u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R Z5433 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2304,(R Z5990 u28 28),Z2304,Z2304⟩,⟨Z3501,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5072 u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1471 u30 30),(R (R Z5531 u93 93) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2581 u52 52),Z6240,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3762,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z615,(R (R Z5204 u90 90) u117 117),Z615,Z615⟩,⟨(R u107 Z1799 107),(R (R Z5637 u96 96) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6524,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,Z4248⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z5766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),Z6772,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4819 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1193,Z5454,Z1193,Z1193⟩,⟨(R u62 Z2354 62),Z6060,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3568,Z7313,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z398 1),(R Z5100 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u16 Z1614 16),(R Z5561 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2634 u52 52),(R (R Z6288 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3835⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5243 u96 96) u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1873,Z5666,Z1873,Z1873⟩,⟨(R u121 Z2955 121),Z6592,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R Z967 u84 84),(R Z5357 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2100 57),Z5817,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,(R (R Z6872 u52 52) u116 116),Z3231,Z3231⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4716 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R Z5392 u90 90),Z1079,Z1079⟩,⟨Z2171,(R Z5848 u117 117),Z2171,Z2171⟩,⟨Z3352,(R Z6988 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z247,Z4849,Z247,Z247⟩,⟨(R Z1312 u28 28),Z5489,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2427 u43 43),Z6136,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3620,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5141 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1726,(R Z5591 u96 96),Z1726,Z1726⟩,⟨Z2741,Z6408,Z2741,Z2741⟩,Z3881⟩,⟨⟨Z811,Z5292,Z811,Z811⟩,⟨Z1943,(R Z5707 u127 127),Z1943,Z1943⟩,⟨(R u57 Z3022 57),(R (R Z6666 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R (R Z5418 u93 93) u96 96),Z1124,Z1124⟩,⟨Z2254,Z5930,Z2254,Z2254⟩,⟨Z3428,(R Z7085 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z320 71),(R Z4885 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1392 u75 75),(R (R Z5515 u93 93) u96 96),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u57 Z2509 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,(R Z7735 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u16 Z564 16),(R Z5181 u84 84),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1758,(R (R Z5613 u96 96) u117 117),Z1758,Z1758⟩,⟨Z2825,(R Z6478 u108 108),Z2825,Z2825⟩,(R Z4046 u127 127)⟩,⟨⟨Z866,(R Z5320 u90 90),Z866,Z866⟩,⟨(R u7 Z1995 7),(R Z5737 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u108 108),(R (R Z6729 u52 52) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4456 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4802,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5438 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2318,Z6008,Z2318,Z2318⟩,⟨Z3521,(R Z7159 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5076 u84 84) u90 90),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1554,(R Z5536 u93 93),Z1554,Z1554⟩,⟨(R Z2586 u52 52),(R Z6254 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3780,(R (R Z7832 u52 52) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5215,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1818,(R Z5645 u96 96),Z1818,Z1818⟩,⟨(R u57 Z2941 57),(R Z6534 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4264 u90 90) u96 96)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5341 u90 90) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5770 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3200 126),(R (R Z6816 u52 52) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4527⟩⟩,⟨⟨⟨Z164,(R (R Z4825 u93 93) u127 127),Z164,Z164⟩,⟨(R Z1207 u56 56),(R Z5460 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2362 62),Z6072,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3574,(R Z7328 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5108 u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z5566 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6356,Z2655,Z2655⟩,Z3859⟩,⟨⟨(R u7 Z719 7),Z5251,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1885,Z5680,Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z6604,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4342⟩,⟨⟨Z973,(R Z5363 u90 90),Z973,Z973⟩,⟨(R u121 Z2115 121),(R Z5822 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3235 u64 64),(R Z6891 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4732 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1102 u30 30),(R Z5397 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2186 u108 108),(R Z5858 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3372,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z292,Z4857,Z292,Z292⟩,⟨Z1353,(R Z5495 u117 117),Z1353,Z1353⟩,⟨(R u107 Z2438 107),(R Z6154 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3645,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z516 u43 43),(R Z5150 u84 84),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1741,(R (R Z5597 u96 96) u127 127),Z1741,Z1741⟩,⟨(R u62 Z2777 62),Z6428,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩,⟨⟨(R u1 Z828 1),(R Z5299 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1951 104),(R Z5713 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3046 121),(R (R (R Z6696 u52 52) u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4788 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5424 u93 93),Z1128,Z1128⟩,⟨Z2258,Z5956,Z2258,Z2258⟩,⟨Z3452,(R Z7108 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z325 71),(R Z4897 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5520 u93 93) u96 96) u127 127),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2535 121),(R Z6208 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1763,(R Z5626 u96 96),Z1763,Z1763⟩,⟨Z2843,(R (R Z6488 u52 52) u116 116),Z2843,Z2843⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨Z877,(R (R Z5326 u90 90) u127 127),Z877,Z877⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5743 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6744 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4807,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z5443,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2325,(R (R Z6024 u52 52) u116 116),Z2325,Z2325⟩,⟨Z3534,(R (R Z7184 u75 75) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5082 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1566,(R Z5543 u93 93),Z1566,Z1566⟩,⟨(R Z2610 u116 116),Z6264,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3803,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5227 u93 93),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4286 u90 90)⟩,⟨⟨Z940,(R (R Z5346 u90 90) u96 96),Z940,Z940⟩,⟨(R u104 Z2071 104),Z5777,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3205 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4562⟩⟩,⟨⟨⟨Z189,(R Z4830 u96 96),Z189,Z189⟩,⟨Z1235,Z5467,Z1235,Z1235⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6092,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3591,(R (R Z7351 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1680,(R (R Z5571 u93 93) u127 127),Z1680,Z1680⟩,⟨(R Z2660 u116 116),Z6370,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3863⟩,⟨⟨(R u71 Z745 71),Z5258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,Z5687,Z1895,Z1895⟩,⟨(R u121 Z2963 121),(R (R Z6622 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4371 u93 93) u96 96)⟩,⟨⟨Z1032,(R Z5368 u90 90),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5828 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3318,(R Z6910 u75 75),Z3318,Z3318⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4758 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R (R Z5402 u90 90) u127 127),Z1107,Z1107⟩,⟨(R u107 Z2232 107),(R Z5868 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3384,(R (R (R Z7032 u52 52) u108 108) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z297 u78 78),Z4862,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1364 u28 28),(R Z5502 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u16 Z2458 16),(R (R Z6164 u52 52) u116 116),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3663,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u16 Z547 16),(R Z5167 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1749,(R Z5602 u96 96),Z1749,Z1749⟩,⟨(R u62 Z2790 62),(R (R Z6444 u52 52) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5306 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1963 104),Z5726,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3059 121),(R (R Z6704 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4793 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z5429 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,Z5976,Z2262,Z2262⟩,⟨Z3471,(R Z7128 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z329 71),(R Z5058 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1459,(R Z5525 u93 93),Z1459,Z1459⟩,⟨(R u121 Z2548 121),(R Z6224 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z599,(R Z5197 u90 90),Z599,Z599⟩,⟨Z1788,(R Z5632 u96 96),Z1788,Z1788⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6502,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,Z4206⟩,⟨⟨Z887,(R (R Z5332 u90 90) u93 93),Z887,Z887⟩,⟨(R u71 Z2018 71),(R (R Z5749 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6756 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4814 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z5448,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2346,Z6040,Z2346,Z2346⟩,⟨Z3550,(R (R (R (R Z7255 u28 28) u52 52) u75 75) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5092 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5549 u93 93),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2626,(R Z6278 u108 108),Z2626,Z2626⟩,Z3809⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z5237 u96 96),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u104 Z1851 104),(R Z5659 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2951 121),Z6576,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4307 u90 90)⟩,⟨⟨Z958,(R (R (R Z5351 u90 90) u96 96) u127 127),Z958,Z958⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5782 u127 127),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3209 126),(R (R Z6861 u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4836 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5472 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2386 126),(R Z6104 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3596,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5120 u84 84) u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1695 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2722,Z6380,Z2722,Z2722⟩,Z3873⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z5266,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1919,(R Z5692 u127 127),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6632,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4394 u93 93)⟩,⟨⟨Z1047,(R Z5374 u90 90),Z1047,Z1047⟩,⟨Z2136,(R (R Z5834 u117 117) u127 127),Z2136,Z2136⟩,⟨Z3322,(R Z6922 u28 28),Z3322,Z3322⟩,(R Z4671 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4707 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5381 u90 90) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2159,(R Z5843 u117 117),Z2159,Z2159⟩,⟨Z3339,Z6964,Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4845 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5486,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2415,(R Z6130 u28 28),Z2415,Z2415⟩,⟨Z3615,(R Z7384 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5136 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1712,(R Z5587 u96 96),Z1712,Z1712⟩,⟨Z2735,Z6398,Z2735,Z2735⟩,Z3878⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5287,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1924,(R Z5701 u127 127),Z1924,Z1924⟩,⟨Z3018,(R Z6658 u108 108),Z3018,Z3018⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4772,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,(R (R Z5413 u90 90) u117 117),Z1116,Z1116⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z5906,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3424,(R Z7058 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z317 7),(R Z4879 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1388 u75 75),(R (R Z5511 u93 93) u96 96),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u104 Z2488 104),(R Z6184 u75 75),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3707,(R (R Z7703 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z555,(R (R Z5174 u84 84) u117 117),Z555,Z555⟩,⟨Z1755,(R Z5610 u96 96),Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z6464,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4026⟩,⟨⟨(R u65 Z854 65),(R Z5316 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z5733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6714 u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4799 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z5435 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R Z5992 u28 28),Z2310,Z2310⟩,⟨Z3503,(R Z7141 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z334,(R (R Z5073 u84 84) u90 90),Z334,Z334⟩,⟨(R Z1472 u30 30),(R Z5532 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2582 u52 52),Z6244,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3763,(R (R Z7821 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z625,(R Z5206 u90 90),Z625,Z625⟩,⟨(R u107 Z1805 107),(R (R Z5639 u96 96) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2938 57),(R (R Z6526 u52 52) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R Z913 u84 84),(R (R Z5338 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2058 104),(R Z5767 u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3197 126),(R Z6775 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4515⟩⟩,⟨⟨⟨Z141,(R Z4820 u93 93),Z141,Z141⟩,⟨Z1203,Z5456,Z1203,Z1203⟩,⟨(R u62 Z2356 62),(R Z6062 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3569,(R Z7316 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5562 u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6292,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3837⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5245 u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1874,(R Z5668 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2956 121),(R (R Z6594 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4319 u96 96)⟩,⟨⟨(R Z968 u84 84),(R (R Z5359 u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2102 57),Z5818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3232 u64 64),(R (R (R Z6879 u52 52) u108 108) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4719 u117 117) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1080,(R (R Z5393 u90 90) u117 117),Z1080,Z1080⟩,⟨Z2180,(R (R Z5849 u117 117) u127 127),Z2180,Z2180⟩,⟨Z3353,(R Z6992 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z259,Z4851,Z259,Z259⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5490 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2428 107),Z6138,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3623,(R (R Z7550 u52 52) u116 116),Z3623,Z3623⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5142 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1729,(R Z5592 u96 96),Z1729,Z1729⟩,⟨Z2744,Z6416,Z2744,Z2744⟩,Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5294 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1945 u40 40),Z5710,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3029 57),(R (R Z6668 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4785 u90 90) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z5419 u93 93),Z1125,Z1125⟩,⟨Z2255,Z5942,Z2255,Z2255⟩,⟨Z3443,(R Z7091 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z321 71),Z4887,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1393 u75 75),(R (R Z5516 u93 93) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u57 Z2512 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R (R Z7737 u28 28) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z586,(R (R Z5182 u84 84) u127 127),Z586,Z586⟩,⟨Z1760,(R Z5615 u96 96),Z1760,Z1760⟩,⟨Z2836,(R Z6480 u108 108),Z2836,Z2836⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z868,(R Z5321 u90 90),Z868,Z868⟩,⟨(R u7 Z1996 7),(R Z5739 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6732,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z5439 u96 96) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2319,(R Z6016 u108 108),Z2319,Z2319⟩,⟨Z3522,(R (R (R Z7168 u52 52) u108 108) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5078 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1557,(R (R Z5538 u93 93) u117 117),Z1557,Z1557⟩,⟨Z2596,(R Z6256 u28 28),Z2596,Z2596⟩,⟨Z3782,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R Z651 u93 93),Z5216,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1820,(R (R Z5648 u96 96) u117 117),Z1820,Z1820⟩,⟨(R u57 Z2942 57),(R Z6544 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4266 u90 90)⟩,⟨⟨Z917,(R (R Z5342 u90 90) u96 96),Z917,Z917⟩,⟨(R u104 Z2067 104),Z5772,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3202 126),(R Z6825 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z166,(R Z4826 u96 96),Z166,Z166⟩,⟨(R u120 Z1212 120),(R Z5463 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6076,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5109 u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1668 1),(R Z5567 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2656,Z6360,Z2656,Z2656⟩,Z3860⟩,⟨⟨(R u7 Z720 7),(R Z5254 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1888,Z5681,Z1888,Z1888⟩,⟨(R u121 Z2960 121),(R Z6614 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4362⟩,⟨⟨Z976,(R Z5365 u90 90),Z976,Z976⟩,⟨(R u121 Z2117 121),(R Z5824 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6892,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4751 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5398 u90 90),Z1103,Z1103⟩,⟨Z2187,(R (R Z5859 u117 117) u127 127),Z2187,Z2187⟩,⟨Z3373,(R Z7005 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z294 u78 78),(R Z4858 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1358,(R Z5498 u127 127),Z1358,Z1358⟩,⟨(R u107 Z2440 107),(R Z6156 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3647,(R (R Z7603 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5153 u84 84) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1743,(R Z5598 u96 96),Z1743,Z1743⟩,⟨(R u62 Z2780 62),(R Z6436 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩,⟨⟨(R u1 Z830 1),Z5301,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1954 104),Z5715,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6698 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4429 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4789 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5425 u93 93),Z1129,Z1129⟩,⟨Z2259,Z5958,Z2259,Z2259⟩,⟨Z3456,(R Z7114 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z326 71),(R Z4899 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5521 u93 93),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u121 Z2541 121),(R Z6212 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5192 u84 84) u127 127),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1765,(R (R Z5628 u96 96) u117 117),Z1765,Z1765⟩,⟨(R u120 Z2857 120),Z6492,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z878,(R (R (R Z5327 u90 90) u93 93) u96 96),Z878,Z878⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5745,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6745,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4809 u117 117),Z88,Z88⟩,⟨(R u71 Z1169 71),Z5444,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨Z3545,(R (R (R Z7246 u52 52) u75 75) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1574,(R Z5544 u93 93),Z1574,Z1574⟩,⟨Z2611,Z6268,Z2611,Z2611⟩,Z3805⟩,⟨⟨(R u14 Z657 14),(R Z5228 u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5655,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z2947 57),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4287 u90 90)⟩,⟨⟨Z941,(R (R Z5347 u90 90) u96 96),Z941,Z941⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5778 u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 Z3206 126),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4564⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4831 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1239 57),Z5468,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),(R (R Z6094 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,(R Z7353 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z440,(R (R Z5115 u84 84) u96 96),Z440,Z440⟩,⟨(R u65 Z1689 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z6372,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3864⟩,⟨⟨(R u71 Z746 71),Z5261,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,Z5688,Z1897,Z1897⟩,⟨(R u121 Z2964 121),(R (R Z6624 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨Z1041,(R (R Z5369 u90 90) u117 117),Z1041,Z1041⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5830,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,(R (R Z6913 u75 75) u108 108),Z3319,Z3319⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4764 u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z5403 u90 90),Z1108,Z1108⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5871 u117 117) u127 127),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3385,(R Z7033 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z298 u78 78),Z4863,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1365 u28 28),(R (R Z5505 u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u16 Z2461 16),Z6168,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3672,(R (R Z7641 u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z548,(R (R Z5168 u84 84) u117 117),Z548,Z548⟩,⟨Z1750,(R (R Z5604 u96 96) u117 117),Z1750,Z1750⟩,⟨(R u62 Z2792 62),Z6448,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4002⟩,⟨⟨(R u65 Z847 65),(R Z5308 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1965 104),Z5727,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6708,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4441 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4794 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2265 u43 43),Z5980,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3472,(R Z7129 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5060 u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,(R Z5526 u93 93),Z1461,Z1461⟩,⟨(R Z2556 u117 117),(R (R (R Z6226 u52 52) u75 75) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3754,Z7800,Z3754,Z3754⟩⟩,⟨⟨(R u14 Z605 14),(R Z5198 u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1790 u43 43),(R Z5633 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6508,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4212⟩,⟨⟨Z897,(R (R Z5333 u90 90) u93 93),Z897,Z897⟩,⟨(R u71 Z2019 71),(R Z5752 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),(R Z6757 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4815 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5450 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2347,Z6048,Z2347,Z2347⟩,⟨Z3563,(R (R (R Z7263 u52 52) u75 75) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z387,(R Z5095 u84 84),Z387,Z387⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5550 u93 93) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2631,(R Z6280 u108 108),Z2631,Z2631⟩,Z3823⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5239 u96 96),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u104 Z1857 104),Z5661,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2952 121),Z6580,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4308 u90 90)⟩,⟨⟨Z961,(R Z5352 u90 90),Z961,Z961⟩,⟨(R u104 Z2078 104),(R Z5784 u117 117),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3210 126),(R Z6865 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩,Z4584⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4837 u96 96) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z5481,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2388 126),Z6108,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,(R Z7366 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u14 Z457 14),(R (R Z5121 u84 84) u96 96),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u65 Z1698 65),(R Z5579 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2723,(R Z6386 u108 108),Z2723,Z2723⟩,Z3874⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5270,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1920 u117 117),Z5693,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6644,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4396 u93 93)⟩,⟨⟨Z1049,(R Z5375 u90 90),Z1049,Z1049⟩,⟨Z2140,(R Z5837 u127 127),Z2140,Z2140⟩,⟨Z3323,Z6923,Z3323,Z3323⟩,(R Z4679 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29267 ok29267)
