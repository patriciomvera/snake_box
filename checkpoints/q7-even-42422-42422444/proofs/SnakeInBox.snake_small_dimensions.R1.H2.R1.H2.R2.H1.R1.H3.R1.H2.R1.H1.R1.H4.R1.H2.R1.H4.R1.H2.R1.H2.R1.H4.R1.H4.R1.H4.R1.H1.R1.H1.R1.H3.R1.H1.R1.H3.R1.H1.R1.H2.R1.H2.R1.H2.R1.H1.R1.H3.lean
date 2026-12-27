import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s27087 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900814491930394668) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 1117024657439916144) (lf 15369412773) (lf 15369412773)) (node (lf 15906480269) (lf 7305793435686459179020) (lf 15906480269) (lf 15906480269)) (lf 69826371108926)) (node (node (lf 774704907479523460) (lf 1035926878798266420) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 909355) (lf 1103512760656707606) (lf 909355) (lf 909355)) (node (lf 1745097) (lf 828753601236353050) (lf 1745097) (lf 1745097)) (lf 1008889888475185176)) (node (node (lf 1237015) (lf 8486511185782886891584) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1130512369932877872) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 7453340383171314171946) (lf 15504023779) (lf 15504023779)) (lf 8412526029114077249560)) (node (node (lf 990879889489084564) (lf 9150566961834990714964) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 7231862342004387381256) (lf 125907571875973) (lf 125907571875973)) (lf 16108085478) (lf 1080947480969691160))) (node (node (node (lf 873787397950718084) (lf 94566456573996) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 1130500272620437512) (lf 11879637129) (lf 11879637129)) (node (lf 16174932169) (lf 747678908983590932) (lf 16174932169) (lf 16174932169)) (lf 3227913)) (node (node (lf 10805715081) (lf 1117004865827602490) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564863632) (lf 1130494776672829472) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1117015867118911640) (lf 8781442900588476366880) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 109960223064122)) (node (node (lf 13745439023113) (lf 1116998269160849472) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 1103490773108179006) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 1071965575314260038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116976278525132824)) (node (node (lf 53328528777241) (lf 1117009263874359380) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893181639) (lf 882806691161735176) (lf 13893181639) (lf 13893181639)) (lf 1153054011731837104) (lf 8043645193033766928412))) (node (node (node (lf 11074117765) (lf 8265042163909842763828) (lf 11074117765) (lf 11074117765)) (node (lf 7181131819) (lf 1103472078054785036) (lf 7181131819) (lf 7181131819)) (node (lf 1080987069563076752) (lf 909808495569223700) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3162395)) (node (node (lf 14161207443) (lf 125351439925306) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 1103489671851704356) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305045) (lf 1071957877390688292) (lf 15101305045) (lf 15101305045)) (lf 1026937272333533268)) (node (node (lf 10805780617) (lf 8486529204579442917448) (lf 10805780617) (lf 10805780617)) (node (lf 5033730115) (lf 138004682096744) (lf 5033730115) (lf 5033730115)) (lf 62129454243941) (lf 900803495471939608)) (node (node (lf 8264866511433774596240) (lf 1080983764853407834) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13490512009) (lf 999873891047030792) (lf 13490512009) (lf 13490512009)) (lf 1859763) (lf 8855419025868775440412))) (node (node (node (lf 10268778629) (lf 8486484157588052852788) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 138001058529300) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734747664404) (lf 6494019608349008805910) (lf 46734747664404) (lf 46734747664404)) (lf 3293511)) (node (node (lf 117110136283283) (lf 900825487046672448) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465551376534) (lf 1103478677137915946) (lf 104465551376534) (lf 104465551376534)) (node (lf 1843297) (lf 7305793449980110340134) (lf 1843297) (lf 1843297)) (lf 8043483061248158040088)) (node (node (lf 1286173) (lf 8265123241897275113548) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 666607518621007880) (lf 55530505183301) (lf 55530505183301)) (lf 16175177957) (lf 8855419023669752184856)) (node (node (lf 15235113123) (lf 9150621013826612281444) (lf 15235113123) (lf 15235113123)) (node (lf 119860459299010) (lf 675616916899020812) (lf 119860459299010) (lf 119860459299010)) (lf 140754200461496) (lf 9150666010240467468316)))) (node (node (node (node (lf 548899) (lf 8265123224305089069100) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 1103464381204840456) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695943) (lf 828747003763834900) (lf 1695943) (lf 1695943)) (lf 17248952513)) (node (node (lf 918828892453707908) (lf 1116991672091082804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 1130494776270176282) (lf 1450033) (lf 1450033)) (node (lf 2040033) (lf 7305793443383040573466) (lf 2040033) (lf 2040033)) (lf 1116976279532273688)) (node (node (lf 18656460823) (lf 1026926275271098432) (lf 18656460823) (lf 18656460823)) (node (lf 32438948806682) (lf 134702926594110) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504007331) (lf 101166881767472) (lf 15504007331) (lf 15504007331)) (lf 9150395792063801491480)) (node (node (lf 10805829787) (lf 8855446078252865290324) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 7453232278088559411208) (lf 125908377182341) (lf 125908377182341)) (lf 16040902862) (lf 1116976278928293912))) (node (node (node (lf 2483101701) (lf 1008905279020417076) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 1130507969201946632) (lf 12416491657) (lf 12416491657)) (node (lf 13758963857) (lf 7453277320681902964756) (lf 13758963857) (lf 13758963857)) (lf 3178765)) (node (node (lf 1319057) (lf 1080980466318344250) (lf 1319057) (lf 1319057)) (node (lf 12148170915) (lf 1103489671583268896) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083866) (lf 1071957877122252832) (lf 51683154083866) (lf 51683154083866)) (lf 1116998269764829248)) (node (node (lf 10268893333) (lf 8486457146985404858440) (lf 10268893333) (lf 10268893333)) (node (lf 141300197744801) (lf 1103490773510832196) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616103) (lf 7305793463174249873470) (lf 61029942616103) (lf 61029942616103)) (lf 7822284261949826400280)) (node (node (lf 1297089471455658008) (lf 1117009264277127252) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15503777987) (lf 1071957875511640072) (lf 15503777987) (lf 15503777987)) (lf 811091) (lf 9150449837458353291292))) (node (node (node (lf 13221798021) (lf 900818889976905780) (lf 13221798021) (lf 13221798021)) (node (lf 11544125602) (lf 1130500272888872972) (lf 11544125602) (lf 11544125602)) (node (lf 1745107) (lf 6125039690877872898070) (lf 1745107) (lf 1745107)) (lf 3211553)) (node (node (lf 46732801122323) (lf 1117019159478976570) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416606359) (lf 1130496976098770982) (lf 12416606359) (lf 12416606359)) (node (lf 14832803997) (lf 7453250308979743342630) (lf 14832803997) (lf 14832803997)) (lf 1026943869403299936)) (node (node (lf 1269787) (lf 1026930674659786824) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 5903588682303826657288) (lf 14161584323) (lf 14161584323)) (lf 62129454243913) (lf 8486421091800106762264)) (node (node (lf 1335331) (lf 1080983765792981082) (lf 1335331) (lf 1335331)) (node (lf 1646729) (lf 5903624713299868942348) (lf 1646729) (lf 1646729)) (lf 2007269) (lf 8486511165991677591580))) (node (node (node (lf 1155085) (lf 8412724202890844700724) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1130488178931875862) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803989) (lf 882806692101259286) (lf 14832803989) (lf 14832803989)) (lf 3211615)) (node (node (lf 117108257235077) (lf 8486457142587358347328) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622837) (lf 1130507971483648042) (lf 16711622837) (lf 16711622837)) (node (lf 794656) (lf 7453376409769309945894) (lf 794656) (lf 794656)) (lf 9150287705672744402968)) (node (node (lf 18143888187405) (lf 1008918475173527628) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 7231799291609604079624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676909) (lf 8486511163792654336024)) (node (node (lf 55528894341157) (lf 125352782151780) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167988804) (lf 828752500785184780) (lf 5167988804) (lf 5167988804)) (lf 2056413) (lf 9150395803058917769260)))) (node (node (node (node (lf 1335429) (lf 1008900882987483180) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1130491476527284232) (lf 1368227) (lf 1368227)) (node (lf 14966972619) (lf 7231844334202947633172) (lf 14966972619) (lf 14966972619)) (lf 3187075)) (node (node (lf 1302663) (lf 105560230330426) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 1130507970409906202) (lf 12953460909) (lf 12953460909)) (node (lf 2039961) (lf 828753601639006240) (lf 2039961) (lf 2039961)) (lf 954848891969896476)) (node (node (lf 10671562903) (lf 8855473088855513284672) (lf 10671562903) (lf 10671562903)) (node (lf 8523341883) (lf 134703731900490) (lf 8523341883) (lf 8523341883)) (node (lf 57181383442500) (lf 1071953475720249392) (lf 57181383442500) (lf 57181383442500)) (lf 918817891968040984)) (node (node (lf 10671579287) (lf 8855464092651374805076) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 7305676339897124077576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129789796400) (lf 8043591149838238384156))) (node (node (node (lf 2483200005) (lf 7822284277342989189172) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 1130512367248523272) (lf 96768164659336) (lf 96768164659336)) (node (lf 16175079625) (lf 909828289731313684) (lf 16175079625) (lf 16175079625)) (lf 3195157)) (node (node (lf 1812111379) (lf 1080983764853276730) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1103512761327796256) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 8781532972581023940640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1026930675263766600)) (node (node (lf 12416393367) (lf 8265123239698251857992) (lf 12416393367) (lf 12416393367)) (node (lf 141300197630113) (lf 1103503967784779846) (lf 141300197630113) (lf 141300197630113)) (node (lf 4353927054535982596166) (lf 8191246189211708604484) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 8855301930079440338968)) (node (node (lf 106113677893785) (lf 1008926171754922074) (lf 106113677893785) (lf 106113677893785)) (node (lf 57729259987013) (lf 7305793433487435923464) (lf 57729259987013) (lf 57729259987013)) (lf 2056437) (lf 9150503880653881835548))) (node (node (node (lf 1630343) (lf 8265096207105371308084) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1103503963892465676) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 720658410730946582) (lf 1794259) (lf 1794259)) (lf 3260711)) (node (node (lf 46732801187861) (lf 8456585274) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259559) (lf 138001058676774) (lf 12819259559) (lf 12819259559)) (node (lf 192420978090074) (lf 855785095410728998) (lf 192420978090074) (lf 192420978090074)) (lf 1117018060974129252)) (node (node (lf 87421711769747) (lf 1035937873914544200) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235342531) (lf 7305541231908302716936) (lf 15235342531) (lf 15235342531)) (lf 66527500738633) (lf 8265096191712208519192)) (node (node (lf 3422871587) (lf 9150621011627589025888) (lf 3422871587) (lf 3422871587)) (node (lf 1486246156249423938) (lf 6493920523659648335884) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 8121147495) (lf 9150611967044938924060))) (node (node (node (lf 1207006484530044932) (lf 9150593965840568942644) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1062944631225090188) (lf 1130496975025029142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728663) (lf 7305793441184017317910) (lf 1728663) (lf 1728663)) (lf 3285391)) (node (node (lf 117110136348821) (lf 8265123235300205346880) (lf 117110136348821) (lf 117110136348821)) (node (lf 2039993) (lf 134701583761450) (lf 2039993) (lf 2039993)) (node (lf 15101304993) (lf 8781559997477323096102) (lf 15101304993) (lf 15101304993)) (lf 774702705905336344)) (node (node (lf 88521223397525) (lf 1026932873683042380) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571876035) (lf 828747002958528520) (lf 125907571876035) (lf 125907571876035)) (lf 62129856929895) (lf 8486529178191163850776)) (node (node (lf 15369281699) (lf 1117019159479009382) (lf 15369281699) (lf 15369281699)) (node (lf 13758980293) (lf 828755799320117260) (lf 13758980293) (lf 13758980293)) (lf 2007277) (lf 1116987273641410604)))) (node (node (node (node (lf 1597575) (lf 9150620983040286703660) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 1130494775062216712) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 7453223277486374420500) (lf 16040845519) (lf 16040845519)) (lf 3260675)) (node (node (lf 9731940489) (lf 1026930672914726970) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 134700510019610) (lf 12953460881) (lf 12953460881)) (node (lf 16711852233) (lf 7453250305681208459296) (lf 16711852233) (lf 16711852233)) (lf 954862086109429812)) (node (node (lf 1237139) (lf 1116998268758081600) (lf 1237139) (lf 1237139)) (node (lf 35738356162593) (lf 16845832296) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 107764488405060) (lf 125909316706469) (lf 125909316706469)) (lf 1026904284635545624)) (node (node (lf 14966579351) (lf 8855473099850629562452) (lf 14966579351) (lf 14966579351)) (node (lf 179225227747394) (lf 828759097586614280) (lf 179225227747394) (lf 179225227747394)) (lf 17248952559) (lf 9150395794262824747036))) (node (node (node (lf 10000343173) (lf 864790091615698996) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 137997836943368) (lf 1400875) (lf 1400875)) (node (lf 1008919579920498832) (lf 7305793440084505690132) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3227927)) (node (node (lf 10403094675) (lf 1035951066443415610) (lf 10403094675) (lf 10403094675)) (node (lf 3557064724) (lf 1103478676735262756) (lf 3557064724) (lf 3557064724)) (node (lf 15101305051) (lf 7453232293481722200100) (lf 15101305051) (lf 15101305051)) (lf 109960223506504)) (node (node (lf 101715094446217) (lf 8412724213885960978504) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231053472) (lf 1130534361910591562) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 130857387704486) (lf 1071964470836527172) (lf 130857387704486) (lf 130857387704486)) (lf 8043681219631762702360)) (node (node (lf 106113677861009) (lf 1035947768177016922) (lf 106113677861009) (lf 106113677861009)) (node (lf 57179504164932) (lf 7453376393276635529224) (lf 57179504164932) (lf 57179504164932)) (lf 2056419) (lf 8855392004271011168284))) (node (node (node (lf 145140366778372) (lf 9150539922645040398388) (lf 145140366778372) (lf 145140366778372)) (node (lf 26391299309580) (lf 1103472078591655956) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698569875) (lf 7305658333195195957270) (lf 14698569875) (lf 14698569875)) (lf 3342661)) (node (node (lf 86321931657363) (lf 8412616123096857378880) (lf 86321931657363) (lf 86321931657363)) (node (lf 104465954128038) (lf 1130525563401519142) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101321375) (lf 999900283486847014) (lf 15101321375) (lf 15101321375)) (lf 6641530511643681980440)) (node (node (lf 981871590655615122) (lf 9150666034429723279432) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 42336097181763) (lf 7231790284410349322248) (lf 42336097181763) (lf 42336097181763)) (lf 60480320979018) (lf 9150539907251877609496)) (node (node (lf 11476983971) (lf 9150666047623862812768) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 666609717644263436) (lf 120410416439491) (lf 120410416439491)) (lf 8121139304) (lf 1035913684658733084))) (node (node (node (lf 95118293049477) (lf 9150611980239078457396) (lf 95118293049477) (lf 95118293049477)) (node (lf 516145) (lf 1103489670912180246) (lf 516145) (lf 516145)) (node (lf 14161600663) (lf 891795196571336726) (lf 14161600663) (lf 14161600663)) (lf 702645113813434392)) (node (node (lf 7822230220957885309074) (lf 8855419045659984740416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 138001058758704) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 909828291207708714) (lf 1859683) (lf 1859683)) (lf 7527082313574408159256)) (node (node (lf 121506840682645) (lf 1117004865827848268) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747322053) (lf 7231844327605877866504) (lf 117111747322053) (lf 117111747322053)) (lf 69826438324327) (lf 1026904286380720152)) (node (node (lf 12148121765) (lf 1117019159881777254) (lf 12148121765) (lf 12148121765)) (node (lf 14832738501) (lf 909828289194442764) (lf 14832738501) (lf 14832738501)) (lf 69826438225983) (lf 864785693569187884))))) (node (node (node (node (node (lf 286725) (lf 9150503889449974857772) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1130480481410842632) (lf 15369281669) (lf 15369281669)) (node (lf 121509793800333) (lf 891789699013197836) (lf 121509793800333) (lf 121509793800333)) (lf 17249018097)) (node (node (lf 918820095555379332) (lf 1116991671688314932) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 516135) (lf 1130534358420930582) (lf 516135) (lf 516135)) (node (lf 2040021) (lf 7453232287984164061210) (lf 2040021) (lf 2040021)) (lf 1026904286984699928)) (node (node (lf 152833727062034) (lf 8855446067257749012544) (lf 152833727062034) (lf 152833727062034)) (node (lf 34088820293674) (lf 1103503966308384816) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789635) (lf 1071950177185366058) (lf 15369789635) (lf 15369789635)) (lf 8486313005409049673752)) (node (node (lf 990879889489084556) (lf 8412724220483030745172) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 828753600028393480) (lf 125908377247941) (lf 125908377247941)) (lf 131957436235982) (lf 1116976278525526040))) (node (node (node (lf 1089541) (lf 9150666019036560490540) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 134702523547656) (lf 12416508041) (lf 12416508041)) (node (lf 16175079631) (lf 7453250299084138692628) (lf 16175079631) (lf 16175079631)) (lf 3260681)) (node (node (lf 11879456905) (lf 112158642372666) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1130496975696117792) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 891813892027105312) (lf 1794139) (lf 1794139)) (lf 136348502523962)) (node (node (lf 18143619768329) (lf 9150503904843137646664) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389089) (lf 1130512370872401982) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820014244) (lf 111063023288394) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 83571339903000)) (node (node (lf 53330676293661) (lf 116556689129556) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 891813890416492552) (lf 127007486189767) (lf 127007486189767)) (lf 974947) (lf 8412580074508629049372))) (node (node (node (lf 13221601413) (lf 8486403092794760036404) (lf 13221601413) (lf 13221601413)) (node (lf 11544125602) (lf 1130494775330652172) (lf 11544125602) (lf 11544125602)) (node (lf 1728595) (lf 999880488116797460) (lf 1728595) (lf 1728595)) (lf 3195163)) (node (node (lf 12013756563) (lf 1117018059967332410) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1103490771363348516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305037) (lf 8191246171619522560036) (lf 15101305037) (lf 15101305037)) (lf 1035944471588290644)) (node (node (lf 12416458905) (lf 1026930673317609544) (lf 12416458905) (lf 12416458905)) (node (lf 5033746499) (lf 5460866824533992112136) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 8855337958876459368472)) (node (node (lf 8265006124671624773784) (lf 1117012562409242714) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1646789) (lf 1071931485487693832) (lf 1646789) (lf 1646789)) (lf 1728691) (lf 9150566931048665137180))) (node (node (node (lf 10268844169) (lf 8855419039062914973748) (lf 10268844169) (lf 10268844169)) (node (lf 97318390243469) (lf 1103489670777962516) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704810516) (lf 7453250300183650320406) (lf 5704810516) (lf 5704810516)) (lf 3342663)) (node (node (lf 99516339658901) (lf 9150503900445091135552) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 1130500274902138922) (lf 12953526453) (lf 12953526453)) (node (lf 794718) (lf 7453367402570055188518) (lf 794718) (lf 794718)) (lf 8412417942723020161048)) (node (node (lf 18143888236565) (lf 9150566957436944203852) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 5903633718300100444168) (lf 55531042054213) (lf 55531042054213)) (lf 16175177933) (lf 9150566928849641881624)) (node (node (lf 1351717) (lf 1035953267077333092) (lf 1351717) (lf 1351717)) (node (lf 119860593516738) (lf 7305604284502109274124) (lf 119860593516738) (lf 119860593516738)) (lf 2056411) (lf 1116978477951549468)))) (node (node (node (node (lf 1161964990027153412) (lf 9150566939844758159404) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8412526040113556504708) (lf 1130485978969063432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1827023) (lf 6125039689778361270292) (lf 1827023) (lf 1827023)) (lf 17248821441)) (node (node (lf 1187975) (lf 900825483422728250) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 1130496975293464602) (lf 4362477613) (lf 4362477613)) (node (lf 1843353) (lf 7305649331493499338784) (lf 1843353) (lf 1843353)) (lf 83571944439832)) (node (node (lf 18656452626) (lf 9150611986836148224064) (lf 18656452626) (lf 18656452626)) (node (lf 1564735) (lf 138001461477438) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1071957878195994672) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 810731504266543128)) (node (node (lf 10805829783) (lf 9150593983432754987092) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 747672311913824264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974385) (lf 8043555121041219354652))) (node (node (node (lf 4630585349) (lf 98963160514612) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 1103489669972656136) (lf 12416589961) (lf 12416589961)) (node (lf 16175079629) (lf 792714905257377812) (lf 16175079629) (lf 16175079629)) (lf 3195149)) (node (node (lf 1450129) (lf 1117009263874179130) (lf 1450129) (lf 1450129)) (node (lf 12148170899) (lf 1103490771094913056) (lf 12148170899) (lf 12148170899)) (node (lf 51683154018330) (lf 7305793446681575456800) (lf 51683154018330) (lf 51683154018330)) (lf 105562176995392)) (node (node (lf 88520954929289) (lf 8855392028460266979400) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288670369) (lf 1103492972534120516) (lf 106115288670369) (lf 106115288670369)) (node (lf 65427989127239) (lf 882809987549134910) (lf 65427989127239) (lf 65427989127239)) (lf 8043645190834743672856)) (node (node (lf 106113677910173) (lf 8412724223781565628506) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503843527) (lf 7231979435594699227144) (lf 15503843527) (lf 15503843527)) (lf 811059) (lf 864776898818342940))) (node (node (node (lf 1122439) (lf 8265060178308352278580) (lf 1122439) (lf 1122439)) (node (lf 1400994) (lf 134702523580428) (lf 1400994) (lf 1400994)) (node (lf 14698586323) (lf 828750302432985110) (lf 14698586323) (lf 14698586323)) (lf 3244321)) (node (node (lf 29139004497941) (lf 126452293746746) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819308711) (lf 1103478676869480486) (lf 12819308711) (lf 12819308711)) (node (lf 14832738461) (lf 828759099599880230) (lf 14832738461) (lf 14832738461)) (lf 1035951068658057312)) (node (node (lf 50031738724379) (lf 1035937872572366920) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 6124949611188743929864) (lf 15235326147) (lf 15235326147)) (lf 66527500755017) (lf 8855355973274968883224)) (node (node (lf 2617548835) (lf 1117012562812010586) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 2007253) (lf 8855446047466539712540))) (node (node (node (lf 42334217805837) (lf 8486511179185817124916) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1130491477466808342) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295802005) (lf 891813891356016662) (lf 14295802005) (lf 14295802005)) (lf 3318163)) (node (node (lf 117110136316053) (lf 8855392024062220468288) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581241) (lf 1130512369530224682) (lf 1581241) (lf 1581241)) (node (lf 1843423) (lf 891803992664358950) (lf 1843423) (lf 1843423)) (lf 702645113209454616)) (node (node (lf 17594132414484) (lf 8486529206778466173004) (lf 17594132414484) (lf 17594132414484)) (node (lf 97926681115941660810297348) (lf 7305586267904576503816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906480301) (lf 8855446045267516456984)) (node (node (lf 10773348927598900822020) (lf 9150666049822886068324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5167988748) (lf 828753600296828940) (lf 5167988748) (lf 5167988748)) (lf 2105589) (lf 900814488306401324)))) (node (node (node (node (lf 1597573) (lf 1026915280154820652) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1103472077786349576) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 7305631310497920057364) (lf 16040714443) (lf 16040714443)) (lf 3195139)) (node (node (lf 1695879) (lf 1116998268757737530) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 1103489671180615706) (lf 11879686289) (lf 11879686289)) (node (lf 15101239497) (lf 7305658338692754096160) (lf 15101239497) (lf 15101239497)) (lf 1026906486007955484)) (node (node (lf 10671562903) (lf 9150620994035402981440) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 138002266783818) (lf 12953575583) (lf 12953575583)) (node (lf 57181383442468) (lf 104465953521726) (lf 57181383442468) (lf 57181383442468)) (lf 954846689523875864)) (node (node (lf 12819095707) (lf 9150611997831264501844) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 7453250292487068925960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584202800) (lf 8264952078723155656732))) (node (node (node (lf 4630683653) (lf 8043645206227906461748) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 1130514566271811592) (lf 101166211170440) (lf 101166211170440)) (node (lf 16174882961) (lf 999900282278887444) (lf 16174882961) (lf 16174882961)) (lf 3227925)) (node (node (lf 5570207763) (lf 1117012562409111610) (lf 5570207763) (lf 5570207763)) (node (lf 3557179428) (lf 1130534359092019232) (lf 3557179428) (lf 3557179428)) (node (lf 9224371956933029609626) (lf 891800694129475616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1035937874518523976)) (node (node (lf 88520954912905) (lf 8486484168583169130568) (lf 88520954912905) (lf 88520954912905)) (node (lf 869299194036617376) (lf 134703462809670) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 891820485338775620) (lf 131407143526599) (lf 131407143526599)) (lf 9150449835259330035736)) (node (node (lf 123705863938201) (lf 8855464095949909688410) (lf 123705863938201) (lf 123705863938201)) (node (lf 40136939708425) (lf 8191237149027105013768) (lf 40136939708425) (lf 40136939708425)) (lf 2007267) (lf 918820094346887196))) (node (node (node (lf 1122313) (lf 8412670159695316156468) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 134699570495500) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 828752501456273430) (lf 1728707) (lf 1728707)) (lf 3309863)) (node (node (lf 83417800140907063963435012) (lf 1117024657037197370) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819259543) (lf 1130507971215212582) (lf 12819259543) (lf 12819259543)) (node (lf 15101321435) (lf 882806693175001126) (lf 15101321435) (lf 15101321435)) (lf 1117019160485757030)) (node (node (lf 120407194837147) (lf 1080973869248757832) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 5682263782215928414216) (lf 15235375299) (lf 15235375299)) (lf 66528037642313) (lf 8412670144302153367576)) (node (node (lf 11476967587) (lf 1035951068054077536) (lf 11476967587) (lf 11476967587)) (node (lf 1486246157188956235) (lf 828743704692031500) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 8523800679) (lf 1026906485403975708))) (node (node (node (lf 95117487743109) (lf 1008905281033994292) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 1130500273559961622) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827015) (lf 8191237156723686408214) (lf 1827015) (lf 1827015)) (lf 3252619)) (node (node (lf 117110136283269) (lf 8412697187890150195264) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 138000118644778) (lf 12953526453) (lf 12953526453)) (node (lf 2105569) (lf 1071947978162110502) (lf 2105569) (lf 2105569)) (lf 9150359763266782461976)) (node (node (lf 88521223397517) (lf 8855473095452583051340) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289283) (lf 6125039683181291503624) (lf 117111747289283) (lf 117111747289283)) (lf 69826572574827) (lf 1026904285038542872)) (node (node (lf 99517413499043) (lf 126452293779558) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906480331) (lf 828759097855049740) (lf 15906480331) (lf 15906480331)) (lf 2007261) (lf 7379562415175108132908)))) (node (node (node (node (lf 1335443) (lf 1035922480751755308) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 1103475376321282056) (lf 12416508069) (lf 12416508069)) (node (lf 13893214409) (lf 828753600833699860) (lf 13893214409) (lf 13893214409)) (lf 3293443)) (node (node (lf 10805715085) (lf 1080973869248479290) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 137999044902938) (lf 16174817457) (lf 16174817457)) (node (lf 16711852185) (lf 8781415878990712094752) (lf 16711852185) (lf 16711852185)) (lf 1008905281637974068)) (node (node (lf 1302679) (lf 105561572851776) (lf 1302679) (lf 1302679)) (node (lf 4362584112) (lf 134706147819630) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260036) (lf 1071964475802632260) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1035911484024504344)) (node (node (lf 14966841503) (lf 9150621005030519259220) (lf 14966841503) (lf 14966841503)) (node (lf 1468229558448218178) (lf 7231916385199915925512) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 16175194289) (lf 810733703289798684))) (node (node (node (lf 11074084997) (lf 9150449850652492824628) (lf 11074084997) (lf 11074084997)) (node (lf 3020251171) (lf 1103512759717183496) (lf 3020251171) (lf 3020251171)) (node (lf 1080977173958426768) (lf 882786897804951572) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3277079)) (node (node (lf 12013707411) (lf 123152416636986) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1130500274499485732) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853205) (lf 828755800930730020) (lf 14832853205) (lf 14832853205)) (lf 954875280248963148)) (node (node (lf 10268876937) (lf 8486511190180933402696) (lf 10268876937) (lf 10268876937)) (node (lf 1153027619828400288) (lf 134705073422430) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 127008761233574) (lf 999907975907491910) (lf 127008761233574) (lf 127008761233574)) (lf 8265042148516679974936)) (node (node (lf 123708011454617) (lf 8855473103149164445786) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512069) (lf 8191246156226359771144) (lf 13490512069) (lf 13490512069)) (lf 2056403) (lf 9150539909450900865052))) (node (node (node (lf 1188989885655097348) (lf 954862085505450036) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 24741830492172) (lf 1130494775867523092) (lf 24741830492172) (lf 24741830492172)) (node (lf 1744981) (lf 7453232285785140805654) (lf 1744981) (lf 1744981)) (lf 3162439)) (node (node (lf 117108257235091) (lf 8486403099391829803072) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465954128022) (lf 134701315325990) (lf 104465954128022) (lf 104465954128022)) (node (lf 14967070927) (lf 101166210678822) (lf 14967070927) (lf 14967070927)) (lf 702645108646051864)) (node (node (lf 119857371906203) (lf 1080973870188331080) (lf 119857371906203) (lf 119857371906203)) (node (lf 46734412128323) (lf 7305577260705321746440) (lf 46734412128323) (lf 46734412128323)) (lf 60480320978986) (lf 954846692342661144)) (node (node (lf 12013854883) (lf 1117015861346893920) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300482) (lf 8781316788803793485836) (lf 981897982156300482) (lf 981897982156300482)) (lf 991350) (lf 1080949679992946716))) (node (node (node (lf 112710479093893) (lf 1026919679543509044) (lf 112710479093893) (lf 112710479093893)) (node (lf 909361) (lf 1103490770423824406) (lf 909361) (lf 909361)) (node (lf 14966907031) (lf 1071939182069088278) (lf 14966907031) (lf 14966907031)) (lf 810731504870522904)) (node (node (lf 7822230218758660702340) (lf 9150566950839874437184) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 1130507971886301232) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 999900283755282474) (lf 6913040483) (lf 6913040483)) (lf 7822230218754297856024)) (node (node (lf 121506840682637) (lf 9150666036628746534988) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840344261) (lf 7305631303900850290696) (lf 125907840344261) (lf 125907840344261)) (lf 7449960551) (lf 8855473066865280729112)) (node (node (lf 11611185285) (lf 1117024657037197418) (lf 11611185285) (lf 11611185285)) (node (lf 15906480325) (lf 999900281742016524) (lf 15906480325) (lf 15906480325)) (lf 69826908110942) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 286739) (lf 8265096202707324796972) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 1103463281693196296) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854107422429315212) (lf 828744804740546580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249018049)) (node (node (lf 918828891648401540) (lf 98964503085108) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 909351) (lf 1130491477735243802) (lf 909351) (lf 909351)) (node (lf 1745049) (lf 7453250302382673575962) (lf 1745049) (lf 1745049)) (lf 1035911486239457304)) (node (node (lf 152833727062034) (lf 9150593972437638709312) (lf 152833727062034) (lf 152833727062034)) (node (lf 34088820293658) (lf 134701986414640) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789603) (lf 882806693846089776) (lf 15369789603) (lf 15369789603)) (lf 810731502924365848)) (node (node (lf 990878240020267148) (lf 8486511196778003169364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 7231871349203642138632) (lf 117111747289221) (lf 117111747289221)) (lf 16108085454) (lf 83571340296216))) (node (node (node (lf 872488965) (lf 1116987274044571692) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 138001058430984) (lf 12416589989) (lf 12416589989)) (node (lf 15101173961) (lf 765693307493105684) (lf 15101173961) (lf 15101173961)) (lf 3293449)) (node (node (lf 1187977) (lf 981901273039798330) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 1130500274231050272) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 999900283084193824) (lf 52232909840411) (lf 52232909840411)) (lf 900825487650652224)) (node (node (lf 18143619751945) (lf 918844283602698312) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197744825) (lf 134702925938750) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 1071967774337515594) (lf 1892455) (lf 1892455)) (lf 7379562404179991855128)) (node (node (lf 53330676293657) (lf 9150666041026793046100) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503794375) (lf 999900281473581064) (lf 15503794375) (lf 15503794375)) (lf 974931) (lf 8486367050803601473564))) (node (node (node (lf 11074183301) (lf 8855337974269622157364) (lf 11074183301) (lf 11074183301)) (node (lf 11544125602) (lf 1103475376589717516) (lf 11544125602) (lf 11544125602)) (node (lf 6107603027) (lf 1071938082557460500) (lf 6107603027) (lf 6107603027)) (lf 3244315)) (node (node (lf 7748434236364146507923) (lf 126450951569466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1103503965503078436) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101304989) (lf 6494019617145101828134) (lf 15101304989) (lf 15101304989)) (lf 1117009264881107028)) (node (node (lf 12416393353) (lf 8855464086054305038408) (lf 12416393353) (lf 12416393353)) (node (lf 13356277955) (lf 5534653800828964536328) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 9150485864056349065240)) (node (node (lf 8265006124671624741008) (lf 119855224012890) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490495625) (lf 5534689831825006821388) (lf 13490495625) (lf 13490495625)) (lf 1126034062429536434) (lf 981870489130188828))) (node (node (node (lf 13490135177) (lf 9150566944242804670516) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577765) (lf 134700107366420) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916693) (lf 8781415873493153955862) (lf 14295916693) (lf 14295916693)) (lf 3162443)) (node (node (lf 117108525703317) (lf 8265096213702441074752) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515701) (lf 134702523826218) (lf 1515701) (lf 1515701)) (node (lf 6510329888) (lf 882796793409601574) (lf 6510329888) (lf 6510329888)) (lf 8486204919017992585240)) (node (node (lf 18143888236557) (lf 981896877409255500) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 6124994647185017716744) (lf 55531042086981) (lf 55531042086981)) (lf 16175177901) (lf 981868290106933272)) (node (node (lf 29140078338083) (lf 1080989262411546724) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 7305631306099873546252) (lf 1679437) (lf 1679437)) (lf 2105595) (lf 7379508371979579588652)))) (node (node (node (node (lf 1106053) (lf 981879285223211052) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1130488177992351752) (lf 1368103) (lf 1368103)) (node (lf 1958095) (lf 828750302298767380) (lf 1958095) (lf 1958095)) (lf 1157561459784024256)) (node (node (lf 1302673) (lf 954868679756480570) (lf 1302673) (lf 1302673)) (node (lf 7583834161) (lf 1130500273828397082) (lf 7583834161) (lf 7583834161)) (node (lf 2040009) (lf 738678306798600224) (lf 2040009) (lf 2040009)) (lf 810733703893778460)) (node (node (lf 10268893331) (lf 1026926276613275712) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 134703329247300) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 882802290967740464) (lf 1876069) (lf 1876069)) (lf 864774695634288664)) (node (node (lf 12819112095) (lf 1008922873220038740) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 6494019600652427411464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856913457) (lf 9150359765465805717532))) (node (node (node (lf 1409392645) (lf 1116991671687921716) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1130511267736879112) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15101173905) (lf 882806691967041556) (lf 15101173905) (lf 15101173905)) (lf 3244301)) (node (node (lf 1204243) (lf 1035947767908483130) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1103503965234642976) (lf 1466531) (lf 1466531)) (node (lf 50033282596890) (lf 8191237162221244547104) (lf 50033282596890) (lf 50033282596890)) (lf 918844284206678088)) (node (node (lf 10805780631) (lf 9150539933640156676168) (lf 10805780631) (lf 10805780631)) (node (lf 141300197695665) (lf 1103503967650562116) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 891817186803892286) (lf 57731273252903) (lf 57731273252903)) (lf 8412580072309605793816)) (node (node (lf 106113677910169) (lf 8855446081551400173658) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 7305766411889671651336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 679987) (lf 9150485866255372320796))) (node (node (node (lf 1237127) (lf 9150503893848021368884) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1103489670241091596) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 7231844335302459260950) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 46731190542357) (lf 131948912394298) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308695) (lf 1130500274633703462) (lf 12819308695) (lf 12819308695)) (node (lf 1826911) (lf 7453277330577507614758) (lf 1826911) (lf 1826911)) (lf 1117015861950873696)) (node (node (lf 1270046982634954770) (lf 8855473093253559795784) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 13624729795) (lf 6493884492663606050824) (lf 13624729795) (lf 13624729795)) (lf 66528037642341) (lf 9150503878454858579992)) (node (node (lf 2885984291) (lf 9150612004428334268512) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 6124985642184786214924) (lf 58829979623499) (lf 58829979623499)) (lf 2007221) (lf 9150593952646429409308))) (node (node (node (lf 1206988891270258692) (lf 1008905279691817012) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1062946280693907620) (lf 1103473178237517846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 101165136936982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3228009)) (node (node (lf 99516339626117) (lf 9150539929242110165056) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526425) (lf 1130514568553513002) (lf 12953526425) (lf 12953526425)) (node (lf 15101321377) (lf 8781541983078813581350) (lf 15101321377) (lf 15101321377)) (lf 774702702684110872)) (node (node (lf 15944663597068) (lf 8855464088253328293964) (lf 15944663597068) (lf 15944663597068)) (node (lf 112713432342723) (lf 675614717875765256) (lf 112713432342723) (lf 112713432342723)) (lf 1080994217999302828) (lf 9150593950447406153752)) (node (node (lf 11611185315) (lf 1080989263351119972) (lf 11611185315) (lf 11611185315)) (node (lf 42336164282380) (lf 7305658327697637818380) (lf 42336164282380) (lf 42336164282380)) (lf 2105581) (lf 981879282807029804)))) (node (node (node (node (lf 1204359) (lf 9150611975841031946284) (lf 1204359) (lf 1204359)) (node (lf 1892519) (lf 1130493675550572552) (lf 1892519) (lf 1892519)) (node (lf 14966972615) (lf 7453205263087864905748) (lf 14966972615) (lf 14966972615)) (lf 3227907)) (node (node (lf 1695903) (lf 954873077803057210) (lf 1695903) (lf 1695903)) (node (lf 16174686381) (lf 1103490770692259866) (lf 16174686381) (lf 16174686381)) (node (lf 16711950549) (lf 7453232291282698944544) (lf 16711950549) (lf 16711950549)) (lf 1035913685262712860)) (node (node (lf 1253527) (lf 1035933475868033088) (lf 1253527) (lf 1253527)) (node (lf 12886466718) (lf 138003608961118) (lf 12886466718) (lf 12886466718)) (node (lf 55531914428452) (lf 1071961177267748926) (lf 55531914428452) (lf 55531914428452)) (lf 981868287690752024)) (node (node (lf 14966579355) (lf 1026937271729553492) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 765686710423339016) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7584153648) (lf 8486313007608072929308))) (node (node (node (lf 4630814725) (lf 8265006135112823734324) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 1130525561388253192) (lf 101166882275464) (lf 101166882275464)) (node (lf 16175079569) (lf 101165002719252) (lf 16175079569) (lf 16175079569)) (lf 3162391)) (node (node (lf 1812127763) (lf 119855223881786) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 1130494776941264932) (lf 3557179412) (lf 3557179412)) (node (lf 9224362949183415074970) (lf 909815092638990368) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 109960223342664)) (node (node (lf 101715631349909) (lf 9150566955237920948296) (lf 101715631349909) (lf 101715631349909)) (node (lf 1153027620231119024) (lf 1103512763877933126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143297191) (lf 8781541999571487998020) (lf 131407143297191) (lf 131407143297191)) (lf 864774699795087384)) (node (node (lf 106113677893777) (lf 9150612001129799385178) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259986953) (lf 882780300735184904) (lf 57729259986953) (lf 57729259986953)) (lf 2007251) (lf 8043735265026314502172))) (node (node (node (lf 145137145552900) (lf 8486457135990288580660) (lf 145137145552900) (lf 145137145552900)) (node (lf 26941055082509) (lf 1130534357749841932) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 6494001593950499291158) (lf 1728659) (lf 1728659)) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 136347898544186) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12013854871) (lf 1103490771497566246) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195727) (lf 891813892429758502) (lf 123710025195727) (lf 123710025195727)) (lf 126452897923174)) (node (node (lf 120407060603027) (lf 1117002666804592712) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 6124985639985762959368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13282196222757368004680) (lf 8486457120597125791768)) (node (node (lf 12013838499) (lf 1117015860944126048) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 7010429357724455305228) (lf 120410416455883) (lf 120410416455883)) (lf 2039929) (lf 1035913683316555804))) (node (node (node (lf 95118293082253) (lf 8486529193584326639668) (lf 95118293082253) (lf 95118293082253)) (node (lf 401451) (lf 134702523662358) (lf 401451) (lf 401451)) (node (lf 1826967) (lf 882787997316579350) (lf 1826967) (lf 1826967)) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 8486484164185122619456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 1130534359763107882) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843361) (lf 828759099868315690) (lf 1843361) (lf 1843361)) (lf 7084360455804573614104)) (node (node (lf 86322065875085) (lf 9150621000632472748108) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 6493974564656153624584) (lf 125907840311491) (lf 125907840311491)) (lf 69826572574823) (lf 8855464059666025971736)) (node (node (lf 125905692565667) (lf 9150666050922397696102) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 7305703363693911605260) (lf 13758980237) (lf 13758980237)) (lf 1941725) (lf 7822284272944942678060)))) (node (node (node (node (lf 1597587) (lf 1080958476085968940) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 1130496974085505032) (lf 11208532105) (lf 11208532105)) (node (lf 15101190349) (lf 7305658332095684329492) (lf 15101190349) (lf 15101190349)) (lf 3178761)) (node (node (lf 11879456909) (lf 1117002666804314170) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1130534358689366042) (lf 16174686353) (lf 16174686353)) (node (lf 15101141145) (lf 7305703374689027883040) (lf 15101141145) (lf 15101141145)) (lf 1116991672695062580)) (node (node (lf 1253401) (lf 9150666030031676768320) (lf 1253401) (lf 1253401)) (node (lf 4362584096) (lf 138004682702958) (lf 4362584096) (lf 4362584096)) (node (lf 1099008066820260004) (lf 999907981276201030) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 83569997725720)) (node (node (lf 1318945) (lf 1035944470984310868) (lf 1318945) (lf 1318945)) (node (lf 179227241021511) (lf 7305703361494888349704) (lf 179227241021511) (lf 179227241021511)) (lf 16175177905) (lf 981870486714007580))) (node (node (node (lf 13221568645) (lf 864790092957876276) (lf 13221568645) (lf 13221568645)) (node (lf 3959791659) (lf 1130534357481406472) (lf 3959791659) (lf 3959791659)) (node (lf 1080987069697327248) (lf 8191246162823429537812) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3293463)) (node (node (lf 14161191059) (lf 1080987063388209210) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 134702523777060) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 7453250307880231714852) (lf 14832853197) (lf 14832853197)) (lf 1026932874287022156)) (node (node (lf 12416393365) (lf 9150593976835685220424) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 1130534363252768862) (lf 1597507) (lf 1597507)) (node (lf 130857387475110) (lf 1071965570348154950) (lf 130857387475110) (lf 130857387475110)) (lf 8412616101106624823320)) (node (node (lf 123708011454609) (lf 9150621008329054142554) (lf 123708011454609) (lf 123708011454609)) (node (lf 110514274869385) (lf 891787499989942280) (lf 110514274869385) (lf 110514274869385)) (lf 2056371) (lf 954848891365916700))) (node (node (node (lf 145140366901257) (lf 8265123228703135580212) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318390292645) (lf 1103478675661520916) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704925252) (lf 747680008495218710) (lf 5704925252) (lf 5704925252)) (lf 3211591)) (node (node (lf 99516339626131) (lf 900825485704495168) (lf 99516339626131) (lf 99516339626131)) (node (lf 101167016493206) (lf 1103512761730449446) (lf 101167016493206) (lf 101167016493206)) (node (lf 14967070879) (lf 1071957877524906022) (lf 14967070879) (lf 14967070879)) (lf 7379400274593406222360)) (node (node (lf 119857237680274) (lf 1117002667207360584) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042021443) (lf 7453151213295266594824) (lf 55531042021443) (lf 55531042021443)) (lf 60480320782378) (lf 8265123213309972791320)) (node (node (lf 15235080355) (lf 1035953265735155812) (lf 15235080355) (lf 15235080355)) (node (lf 113263389532354) (lf 5903633720499123699724) (lf 113263389532354) (lf 113263389532354)) (lf 991336) (lf 1116978477548781596))) (node (node (node (lf 112711552835717) (lf 8855473082258443518004) (lf 112711552835717) (lf 112711552835717)) (node (lf 352295) (lf 1103503964563554326) (lf 352295) (lf 352295)) (node (lf 122059885166742) (lf 7305631313796454940698) (lf 122059885166742) (lf 122059885166742)) (lf 900803497418096664)) (node (node (lf 7822230220957683957892) (lf 981890280339488832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 1103489672657010736) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 101166479114282) (lf 7181475939) (lf 7181475939)) (lf 8043591147639215128600)) (node (node (lf 121506572181645) (lf 1117004866230616140) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 720650714149552136) (lf 125908377215173) (lf 125908377215173)) (lf 8523735147) (lf 9150620972045170425880)) (node (node (lf 15369347237) (lf 131949851967594) (lf 15369347237) (lf 15369347237)) (node (lf 13758931085) (lf 101164465848332) (lf 13758931085) (lf 13758931085)) (lf 69826908110910) (lf 8486403088396713525292))))) (node (node (node (node (node (lf 548883) (lf 9150539918246993887276) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1130484879457419272) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695947) (lf 675621314945531924) (lf 1695947) (lf 1695947)) (lf 17248952545)) (node (node (lf 918828892453732493) (lf 9150666023434607001652) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 909375) (lf 1130493676758532122) (lf 909375) (lf 909375)) (node (lf 1843401) (lf 891813891624452122) (lf 1843401) (lf 1843401)) (lf 1080947482513244184)) (node (node (lf 152833727062034) (lf 1008911878103760960) (lf 152833727062034) (lf 152833727062034)) (node (lf 34088820228122) (lf 1130534360165761072) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504007363) (lf 891813893100847152) (lf 15504007363) (lf 15504007363)) (lf 8855247886883911794712)) (node (node (lf 990879889489035404) (lf 1008922871877861460) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 7305658325498614562824) (lf 125907840311429) (lf 125907840311429)) (lf 131957436235982) (lf 9150666008041444212760))) (node (node (node (lf 1409359877) (lf 900818886352912436) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 1103486371437723656) (lf 11879620745) (lf 11879620745)) (node (lf 16174915785) (lf 7305703368091958116372) (lf 16174915785) (lf 16174915785)) (lf 3326217)) (node (node (lf 11879587985) (lf 1008922871206674490) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 134702523744288) (lf 1482931) (lf 1482931)) (node (lf 51683154083914) (lf 101165808025632) (lf 51683154083914) (lf 51683154083914)) (lf 1035933476472012864)) (node (node (lf 84122774184073) (lf 8043735289215570313288) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691323553) (lf 1130534361105285182) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 130854232637544) (lf 61029942616135) (lf 61029942616135)) (lf 7527136356769936703512)) (node (node (lf 1297071879269613592) (lf 1080980467258097748) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 13893165251) (lf 101164197412872) (lf 13893165251) (lf 13893165251)) (lf 974899) (lf 8855301932278463594524))) (node (node (node (lf 13221666949) (lf 9150485879449511854132) (lf 13221666949) (lf 13221666949)) (node (lf 1409195) (lf 1103478675124649996) (lf 1409195) (lf 1409195)) (node (lf 5704933443) (lf 828747003898052630) (lf 5704933443) (lf 5704933443)) (lf 3178785)) (node (node (lf 1220629) (lf 1080990361923141690) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 1130534359360454692) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 828755801064947750) (lf 14832804045) (lf 14832804045)) (lf 119855828156506)) (node (node (lf 6789122479188201341064) (lf 9150611991234194735176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624713411) (lf 5682227753418909384712) (lf 13624713411) (lf 13624713411)) (lf 66528037642343) (lf 900803496814116888)) (node (node (lf 8265006124671490523280) (lf 9150666044325327929434) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13490495625) (lf 5682263784414951669772) (lf 13490495625) (lf 13490495625)) (lf 2040053) (lf 8412724189696705167388))) (node (node (node (lf 7379382255801213173892) (lf 981883683269722164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 137998642249748) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804037) (lf 8781442895090918227990) (lf 14832804037) (lf 14832804037)) (lf 3195211)) (node (node (lf 99516071190661) (lf 8412670166292385923136) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 138001058709546) (lf 12416622745) (lf 12416622745)) (node (lf 6510329888) (lf 8781532975879558823974) (lf 6510329888) (lf 6510329888)) (lf 8855139800492854706200)) (node (node (lf 15944730714125) (lf 9150593979034708475980) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 828744803935240200) (lf 55531042021381) (lf 55531042021381)) (lf 15906676941) (lf 8412724187497681911832)) (node (node (lf 55528894275619) (lf 1117018059967381604) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 7453205258689818394636) (lf 42336231399437) (lf 42336231399437)) (lf 2056429) (lf 8264952087519248678956)))) (node (node (node (node (lf 1204357) (lf 9150593961442522431532) (lf 1204357) (lf 1204357)) (node (lf 161635054706722) (lf 1103469878763061256) (lf 161635054706722) (lf 161635054706722)) (node (lf 13893198023) (lf 7010483405318030360596) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 1695889) (lf 981890277923356730) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 138001058578458) (lf 62126769446957) (lf 62126769446957)) (node (lf 1646745) (lf 6272640670563140157472) (lf 1646745) (lf 1646745)) (lf 900805696441352220)) (node (node (lf 10268893331) (lf 1035933474525855808) (lf 10268893331) (lf 10268893331)) (node (lf 8523358271) (lf 134703463465030) (lf 8523358271) (lf 8523358271)) (node (lf 57731139018789) (lf 891809490222497840) (lf 57731139018789) (lf 57731139018789)) (lf 900803493190123544)) (node (node (lf 14966595743) (lf 8486529211176512684116) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 828755799051681800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584202856) (lf 7379508363183486566428))) (node (node (node (lf 2483134469) (lf 7379562419573154644020) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 1103490769484300296) (lf 101166882275492) (lf 101166882275492)) (node (lf 16174915729) (lf 891813891221798932) (lf 16174915729) (lf 16174915729)) (lf 3260685)) (node (node (lf 1543675923) (lf 119853881704506) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 134700912672800) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675210) (lf 882793494874718240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1008916276754251848)) (node (node (lf 10268893321) (lf 954873080621727816) (lf 10268893321) (lf 10268893321)) (node (lf 141300197695649) (lf 134703328591940) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 1071961172301643838) (lf 61029808136231) (lf 61029808136231)) (lf 8486367048604578218008)) (node (node (lf 123708011454623) (lf 9150593986731289870426) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 855758702970912776) (lf 1646665) (lf 1646665)) (lf 64877763379250) (lf 900805695837372444))) (node (node (node (lf 1368199) (lf 8043735278220454035508) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1103490769752735756) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 7305631311597431685142) (lf 14295916691) (lf 14295916691)) (lf 3195173)) (node (node (lf 46732801155093) (lf 136347495776314) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416508055) (lf 134702523793446) (lf 12416508055) (lf 12416508055)) (node (lf 69825498701915) (lf 8781442903887011250214) (lf 69825498701915) (lf 69825498701915)) (lf 1035953267681312868)) (node (node (lf 1270064574820999186) (lf 9150620998433449492552) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 14161600707) (lf 828739306377019400) (lf 14161600707) (lf 14161600707)) (lf 62129454227529) (lf 8043735262827291246616)) (node (node (lf 2886000675) (lf 1026943868799320160) (lf 2886000675) (lf 2886000675)) (node (lf 1486237360156401730) (lf 6272559594774731063308) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 8523817079) (lf 1008892086894460956))) (node (node (node (lf 1207006483456303108) (lf 8855446060660679245876) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1062946280693907596) (lf 1130494776001740822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728711) (lf 1071957876451164182) (lf 1728711) (lf 1728711)) (lf 3309929)) (node (node (lf 117108525670533) (lf 954868682575216704) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515673) (lf 1130525563669954602) (lf 1515673) (lf 1515673)) (node (lf 1843421) (lf 909818391173873702) (lf 1843421) (lf 1843421)) (lf 8043555118842196099096)) (node (node (lf 17594132365324) (lf 9150611993433217990732) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111478853827) (lf 5903651732698609958920) (lf 117111478853827) (lf 117111478853827)) (lf 1957999) (lf 1008889887871205400)) (node (node (lf 12148056227) (lf 1117018060370149476) (lf 12148056227) (lf 12148056227)) (node (lf 5167939596) (lf 7453232280287582666764) (lf 5167939596) (lf 5167939596)) (lf 2105565) (lf 94565114003500)))) (node (node (node (node (lf 1335431) (lf 1035922479409578028) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1103473177297993736) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 720657311219318804) (lf 16040714439) (lf 16040714439)) (lf 3252619)) (node (node (lf 113260302041222) (lf 1008916274136809530) (lf 113260302041222) (lf 113260302041222)) (node (lf 132504104607917) (lf 1130514567479771162) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101239449) (lf 747685506053357600) (lf 15101239449) (lf 15101239449)) (lf 1116987274648551468)) (node (node (lf 10671546515) (lf 1080969471202246720) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 16443179112) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 891820490707484740) (lf 130307497681093) (lf 130307497681093)) (lf 1008889885857628184)) (node (node (lf 12819095703) (lf 1035944469642133588) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8781415865796572561416) (lf 1630279) (lf 1630279)) (lf 16175194349) (lf 8855247889082935050268))) (node (node (node (lf 9463472261) (lf 8412580087702768582708) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 134699302060040) (lf 101166882259080) (lf 101166882259080)) (node (lf 1080987069697327304) (lf 1071957876316946452) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3211543)) (node (node (lf 10134659219) (lf 1026943867054456890) (lf 10134659219) (lf 10134659219)) (node (lf 29140413874196) (lf 1103475378200330276) (lf 29140413874196) (lf 29140413874196)) (node (lf 9224371956382669815962) (lf 828753601907441700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1117002667811340360)) (node (node (lf 10805780629) (lf 981894678385999944) (lf 10805780629) (lf 10805780629)) (node (lf 1153027620231119008) (lf 1130534361642156102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 130857387704518) (lf 999906876395864132) (lf 130857387704518) (lf 130857387704518)) (lf 7822320290746845429784)) (node (node (lf 123708011454621) (lf 1026940570264436826) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 8781532959386884407304) (lf 57729259970569) (lf 57729259970569)) (lf 2007219) (lf 8486457122796149047324))) (node (node (node (lf 1188989885655097348) (lf 8855392017465150701620) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 26391299309604) (lf 1130491477332590612) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698569923) (lf 828753600967917590) (lf 14698569923) (lf 14698569923)) (lf 3195205)) (node (node (lf 83418980840616371656237060) (lf 7822320312737077985344) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819161239) (lf 1130514568285077542) (lf 12819161239) (lf 12819161239)) (node (lf 15101321423) (lf 909828290939273254) (lf 15101321423) (lf 15101321423)) (lf 131950456062064)) (node (node (lf 86871888846994) (lf 109959619362888) (lf 86871888846994) (lf 86871888846994)) (node (lf 1613893) (lf 828743704423596040) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 8855392002071987912728)) (node (node (lf 15235063971) (lf 123153758896224) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 7305577262904345001996) (lf 120410282221763) (lf 120410282221763)) (lf 8121139304) (lf 9150620974244193681436))) (node (node (node (lf 112710479126669) (lf 8855464075059188760628) (lf 112710479126669) (lf 112710479126669)) (node (lf 401447) (lf 1130507970141470742) (lf 401447) (lf 401447)) (node (lf 1630359) (lf 8781532967083465801750) (lf 1630359) (lf 1630359)) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 981890278997311552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 134702523875376) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 7453277332776530870314) (lf 17248821409) (lf 17248821409)) (lf 7379508360984463310872)) (node (node (lf 88521223348365) (lf 1035940072937799756) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 828750301493461000) (lf 125908377182403) (lf 125908377182403)) (lf 7584211047) (lf 9150611964845915668504)) (node (node (lf 125906229436579) (lf 1080990362862747750) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 891813890684928012) (lf 112713566560397) (lf 112713566560397)) (lf 1153058959936815324) (lf 8043645201829859950636)))) (node (node (node (node (lf 1597603) (lf 1116987273641803820) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 1103478674856214536) (lf 12416589991) (lf 12416589991)) (node (lf 16174932173) (lf 7453232284685629177876) (lf 16174932173) (lf 16174932173)) (lf 3211529)) (node (node (lf 1187981) (lf 109959619084346) (lf 1187981) (lf 1187981)) (node (lf 132504104607889) (lf 1103473178908606496) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950489) (lf 792721502327144480) (lf 16711950489) (lf 16711950489)) (lf 98965107228724)) (node (node (lf 18143619768341) (lf 1080969472141819968) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362469408) (lf 1103489673596534846) (lf 4362469408) (lf 4362469408)) (node (lf 1099004218327990436) (lf 108864000032838) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1080947480969297944)) (node (node (lf 35736342732825) (lf 1080980466318524500) (lf 35736342732825) (lf 35736342732825)) (node (lf 179227241013314) (lf 792708308187611144) (lf 179227241013314) (lf 179227241013314)) (lf 17248952497) (lf 1116978477548388380))) (node (node (node (lf 10000375941) (lf 8043681235024925491252) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1103464381473275916) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069697294480) (lf 891794097059708948) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3326231)) (node (node (lf 10403111059) (lf 1117015860944044090) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 138001058660388) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853149) (lf 828759099465662500) (lf 14832853149) (lf 14832853149)) (lf 1008922873824018516)) (node (node (lf 101715631349897) (lf 1008916276150272072) (lf 101715631349897) (lf 101715631349897)) (node (lf 4765294659) (lf 134706147213416) (lf 4765294659) (lf 4765294659)) (lf 1071983720075411622) (lf 8486403077401597247512)) (node (node (lf 7084274890716363292816) (lf 1035947769519194202) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1646791) (lf 8781541966586139164680) (lf 1646791) (lf 1646791)) (lf 1859795) (lf 8265123215508996046876))) (node (node (node (lf 9731907717) (lf 8412697181293080428596) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 134702523645972) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704925204) (lf 8781397859094644441110) (lf 5704925204) (lf 5704925204)) (lf 3260743)) (node (node (lf 117108525670547) (lf 9150485886046581620800) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465954029718) (lf 1130534359494672422) (lf 104465954029718) (lf 104465954029718)) (node (lf 1008928926708908190) (lf 7453340380972290916390) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 7822122132363240767512)) (node (node (lf 119857371898002) (lf 9150539935839179931724) (lf 119857371898002) (lf 119857371898002)) (node (lf 46734412161093) (lf 8191020976244990836744) (lf 46734412161093) (lf 46734412161093)) (lf 58830449360938) (lf 8412697165899917639704)) (node (node (lf 12013887651) (lf 8855473108646722584676) (lf 12013887651) (lf 12013887651)) (node (lf 119860593524939) (lf 828744804203675660) (lf 119860593524939) (lf 119860593524939)) (lf 17249018041) (lf 85770363551772))) (node (node (node (lf 112711552966797) (lf 9150620987438333214772) (lf 112711552966797) (lf 112711552966797)) (node (lf 516139) (lf 134700241584150) (lf 516139) (lf 516139)) (node (lf 1843413) (lf 828752501724708890) (lf 1843413) (lf 1843413)) (lf 954846692946640920)) (node (node (lf 7822230220957885309060) (lf 8412724209487914467392) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 1103490772168654896) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 1071957877793341482) (lf 7181492323) (lf 7181492323)) (lf 8264952076524132401176)) (node (node (lf 720662262378037388) (lf 8412697198885266473044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853765) (lf 828752500516749320) (lf 117111478853765) (lf 117111478853765)) (lf 132507192058063) (lf 1035911485635477528)) (node (node (lf 12148056197) (lf 136347898544234) (lf 12148056197) (lf 12148056197)) (node (lf 14832738445) (lf 1071957875780075532) (lf 14832738445) (lf 14832738445)) (lf 69826907979838) (lf 9150485875051465343020))))))
set_option maxRecDepth 524288 in
private def p27087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a346ff827715111bc62ec85bd102620ac3788dad0326246c18a82dd05220a6c10a881d0b02382c40b46f18bb2204c2d885e50de20a44190829b048e20745458773042a178454d88170a8e207a3b9c27d15111bc62ec88131b862a142d885bd0b72179c18a819714d2224416e82ef044a08ac1788a0d1536147409187730de21e0c14a854d0f0122466fe8b390c220a04545482b902616c42de85b90bce208414a829113fa0c540c981971212243c16e4813905616c42de85b90bce38745488813052a224418689fd12120b64487c219042a2a6c28e89f30a8227a2484c5b10b72179c11282f1153614744ff854d13d1224670e881305220a542de8909042a0b644488a9a921316044888a9c90273874548882b0b6216f42dc85e710420c343fc829b05d6207416c8219042a2a6c28e88170a82204a448c5b90b6208942f3851d1122087c3fc8909052a245c2a088c1121d224614882fd05362074409854d103d20ae2de87ef052a0a44466882b1c1e2242460c5390a76105c2c248918b6216e42f38a8f044a0bc454d851d119e1534460482b862a064c70c45d98b7a176446888911056387c6d6819312360c5416e829b042a233446285811c15387e41588910bb238665478dc3150a0bbc11582cd1c321c72415c8910bb216c42dc85e71c3a2a3c1128a870a3a23040f482e5105538762de8e0f9b5a0b6c6d685bd043e0b82448c5d90b6216f42dc85e71c1e38746d68e1511220b84172821b10562aec28e81e91181224670a8e1f05d6224270fcdad0b7a17942f3828f119a0b8410a8d949c3b2a342ec8e0f1c3709e45484e0f849a091c6cb8a8b151e0bbc6de82cd1c1e1c745428e1994d2048c5064d978326365c48d8af89c27074c12445d98b7a384c185823d06120a9470d8dad0bb20c3470c85bd1c3a0bac16d4e1d8b6216f441c82e5057d386e12682471515386670a8e1784360b8270acdad0b7a0b6a2ecc5b10b7a16e42f382db05c20bc410d821513fe14744f985d113d2150c2ec4e13847a0c1a708cdcf0675383e1158229151a093c5434dad832236b2706c5e3017205d40ae4e0b8aea18426cbc1931b5a16f41448dbf12360c546cb82dc9b9f026c6e74e0987fa021254bca8b0aae2a5a6d3c08d0142369a6b0cd611419381e1238dff1c0138162dc853b0b11380e20680969c0309d413b8ac89bff0a246df8dfd1b2f08546cb85809bab37540854dfd842a36626fdc0b91b7536a60468da89bf30bb418a4df7851236fa6fac64b0c4319cc3104dbf8c2209ec6df4df3854a0aca48dc2eb0629244648789110aea246a099c039026537c62de8dbd05b918ae33b862a9bdf01040404ded836e0cea6f5c09f07fa37a602180849bcf00dc0404de5919615cc4624127809a17a46f280670256049c0c04de58bd200dc01c81849bc7101c2f18db09bc316f416e4ddf86860e7a6eec2eb045d376e00d824a9b7f36fc56682850c2137660548dd789ea07126eac0ad016a36ec545400180aa00040814dd38aae2c4a6e8c407012d247e33986389223247c48b85791221373e0bb8da89b9b19d431a4dbf9672366e308828105962b9a59cc1d9049518466cd8610960f0eec1c7461195be18446df8b39160e097c13e8af49b670a4418a4b3984ee2b7a52ac2eb067518466df8dcb0bce184457a827104fa086456f46438cee190a308ca551b7e372c6e18ab3049a178c12e824b158e006c00f802f1b762a740b2806d0c5218443208db3062a02540cd819707c62cf45418b39016a12940a74db39b7e36cc6e5c5e71b9309bc6e3c2731b8b074c125465b8cea196a6e1c18d064e0c526dfcdbf1639191e32381a89b4f17946d34dc18b7a013402782dc9b7f091c57a82cb04fa2b7a6dec18d06460c5230bc6170c7204126ddc1931b3d36e631d86710ca136de08180551b6b18d433a861c8c6319dc3184db386422c726d8c3f507bd36be27e85589b5b178c6d5c0bf02bd36a601f80809b4f028c19d83149b4b173c2fe4da3842a14e26d0c5d30bf9367e2f1815e9b3b173c2ec4d9b85962c726ccc589012a0c526cbc5e70bca0a6c6cac5a11b2710342c441dd8aa6175a0edc1db03ba17126c8c2990675363e0d084e49b1b045416e4d8b8ba2152c2eb4d89829605aa6c3c5cd054e0b026c2c5c70c0617826c1c1d5004136060d2831c853f0a7c04b4d7f803600742854d7d83c20912220c5b90b66353a21bc437011e11026bdc00f003a0e326b1c2bb017603d24b9c34d1ac525b6207834d07c525ae4b5896d0a8215344ba496d92f6150c4b9496b92de25b42a3896a9af3023c04a81c08267012c050813300cd35de32f8d758ce218ea0ebc093004107560ea81d70b8935ce20883e29ae3050c2504d6f809602a40a083c900cd35b620c80969ad7133c2734d578142012c0a08d569ad3128c6ad8d60838f04dc25041c3838e02340e14d6789da3596205843e9ac7103c1ed44f789ee13c42fb4d619466129451a4d5f8b9a08042914d55868e35526aec40900a20eec1a283ac841310241044d5b831e13b420584de9ab3012c0528d57878a019a6aac3f11aa7101c1ed4209878210fa0fbc20903ee00826a8c5bb0b6a353e26585f69a9b0f342534d4b879a15726a4c4c30bed351e10a82dc9a8b0f34256444f889a113c0104d438bb6169c1594d41851e165269fc28f04ad) (q (ReplayFast.packedGroup 6 0x1e0456348af8916121c03347c5800217a451e8d61146a284445a8a1d1b3e060c3e28a028f0316f4170811b0f02000445747818f02092c00b88c5159302ac2048096918b1e041258017118a2ad6055840b012d231631c88c50b7214fc00085e3143228f45188d61156a28d2457c8c514511e064578780919b105c04b48af959218e44578a86918f231c46648af915e23162de8acc915f00042f185b9143228a45198a3d0602155c4578d6108f614fc4628a30959b08ac16c4ac9800228741158ae6918323042c04abb8832381254ec91706420b72415cb39105529ce18c81a694b711d4170482b9c3e20ac57148d19b5a1e02409c5bd043e0b6a31ec65b0c3918e620688128b7710346de88d0800316ec31c8dbf0c7a09d4000463f881a1612000c0010c7216ec2068a9d14e62bcc52d8e1905ae2bac1da863e94b718f400085bb081a29cc70046398c7a16ec52d863894e3027c043463994e218e2541c09f010129c62dd8e1f081a16ec0008a7114e62ba2538c2790c7b16ec5388dbf14e216ec000840d14e62b8c55d863d15052aee20685890b720e5c29d82cb15f129c62dd8abb167229c45714abb8b762b1c57d4ab58bf214bc4df4a718b76387a31fcaed14e20d0c6ea863f0cc60e62544c5e3139227042bc89ba950709f456645bb95922ce402785bb16462a0c1408a88916b178c18085f911692a262068409166d2a0e2048aea8b772b2459c800115120b5c2dd881315062aec55a45bb95122b2416b8b390b762a0c2058ab48b770e5c2dd8b0095132b24544804f164700045934a8995922ce42068a88956b2ad45774b01883211f2564cb23160200045644b278156025a591c40d16021844000831506420a145684b019602204c31c47c582ca1f12580c40d0c712bd632e86678cee199a56fc0a703812b5e021808295a7178c1f14ac9862a0c8405588d19b82025a463c58b11a215d46f288c69577178c55d4ac784f20a0c5664abb89d6137a55ac2811679231629788c48fab15cc2ba8de502961f52559c611164d2a9620383e2954700940384a9d8826178c1f18019153a1612539c24b002e29ca54ec5e3151a0f7a539c5e7048e092c04b81d314e52a5e16b853a951b10bc04b4a73813e09ca521c0a91c0518f62c28e190b362c02000c0011672290c04a8a731b3618f413f828116463864593463d96722ba45758e190c792a2631e8a8c94e72a240cd8a89032e29ca544ca891486000459c8a8d95d20a04593410582460412545c34707c52a260008b39148618f2543c5d9152e2a72106c08d04191f162f185f9094a1f1231ec27f0c792a0e2668a73872e29be2dd847c94b72ce44154a49824629a2521c001012a08542c4482b9c3e09e457441018392073c0804001812a20ac2c28001032e2924141827704fa2ba45218afa9493025441585850002065c569827f04f22b245668a43852a091a415c001032e18e631c8285050e2b4a31ccadf05062c9a000c00114de18e41428a828c73000404a863914e229bc123858504ee0a545394639800209f4537410184962a8a000c82b0c72000404a827704fa0a1457d8ae914862c9a000c6390002040404a8df104ee09f41428aa515462acc521c247052a1612415c1010b7a0c2c1704639800204042de8aa11be20b82312c61d0cea18d4082420d87fa020a000c123041a18940008a8914d218d433a861d0c722ad431dc02900a918e6046805500460094521882101022b341308e008003083413b8639151a0004543825d04fa2a2a000c123041a02540e58001050a19ac54e865314b518e613b8639024629a431a86750c3a18ec5248651804a015231dc12314d218ec33886510c6a19d430e809504fa01541428003005220ac52dc20f0a4a1622415caf504ba2b1a312c6250bd2067410681830c73048c31c8a690c6a19d430e863b0ce21944091809500aa09dc13e8285000600a455d820f1b3e14942c48af48c73083413b827d151a367c54546258bd20674106818302c2048c0808a89016a29a431c86730c8a053c3128de315ad18962de84a515b2066c170420d8bc6064c0c4820d0c4a386c5698aa11c16383c56482470496093400d815d02c220ac18c8acd1bfe367c3388a430c5e01b2415c1231c16069c415864d1b2e19c452d862f1c1a01b45214e1b967206540c98dad1c3a2ba459c80950b760a1c70d8af49c3f09fc13a8afa9c3b06540c98dad012a16ec13f8281164e386e2c4853508f9386629a85889c1f08340c9827f15a5382e01280271486383452d4a7780560edc02b463d850e2bd2312cdad032629dc1068a6f167209fc53840018c4a18f4000420d9b5a064c2de820d05c137fe31d81098246042255dcabb1b8a2b8a12ec1d304b937be0e9826e8cc719543314d9f84be091a6cbc0b1015e2a246d68a6e84bb09741244a9b9bea069a460c5b911812a46310862c94d302d4081491783260c52488cd9f0172061a487c189030d2426204853691230c3418d482b834e040c48f864a904302741318dee8c3719ac30d48138b3616123f7c3a508f91dce222845e8de30a9415a45d98bb21bc43b988130fde2bec13a8ae91672207613b8ad28fdf36b42de85e705c20b6c59c821b05d609b43f747f9854a0c223f7c7ef10420c343fc481785d60cd2409c6f1151a1dcc70d47818b7a0b823b9c6f11b2e) (ReplayFast.packedGroup 6 0xdc0414c99881a160a64ac4db08a212ba641c191017e055a631c56b08092e4e0368ccd035119de2e281d50ced2c5618c87da95df114425c84d3095d083605c818902e2055a0a6caef029a08346648c8317262c5464c812318c633e258acb1519f1318e63182cd19dd2c561418b151a0113de64a8dcf02ee00fc13382630386358c2e584f69ab713cc2fb45338a66171266fc50b0b89325619580a71b9e05dc01f826704c6020c6b184c70b96321262dc4c90bed083613e814d1ab62e2466f8c950246335c62d82cd041933c61a8834f0b89337e66b8aef029a029c08e832b04fe337c0c68dd699c72a1c1c64c85866217da337c40907590536577866f19c605346428cf8997b11142534c85990a0b3463180b5044a2c0465e414d8cde0534677c2831a0133a615382be99c719bc5778b93190708ac67c4bef809a065c04b4af3952201ba323cdcd0c8d19be13e814c8c830134579414d95de320c6648d5b171205345f7866f0c8233a4055828119e200946714ce98642335a671c0550c3e18ac036824d1973166c1504c1f8b3e16742fb4a8989f61452320c16102ca059c64a8c1f014e0c9c0c681bf026a335a106c27f19bd0536577809d1ab62e246418cc9029a325413f8cdf041a008c014802b1972338c1318e08841b015430e8dcd041a0a046ab8cf08c4b131c2fb420d9492316a0a6ccd70c4a356c5c48cc915de08340bb8c1f004e053430e805b04fe337c0c6866b19d20ed4677414d990602c46648dcd0c8205345448cde829b0c040a6462582c2335c106caef190633246ad827f19be2e244108cb900520b3462d80b50c4a02741958cef076e338c0a1820d037d356e6ad8cd6956b066c55a4d67833635b26b1c0f701fe02ec15f4d61867e0e626adc22b15dd3566024838c9aaf065c0268e0299ef06a40378ccd8c56192259eca8707212cde16985c4964f18cc3164b239bea06a258ec2a506052c5608e8323031a3762589c1031aea002a312c62500b52c2e20484389603189431d4325864a17da57dc34507192be600f838e95df2bbc666827d19ed2bbe13a827719912bb600d820a95d707541054ae9882e2b661a283ac95930dec2b384410a352aee05a86178c2e18b254ec62100a92a6e1a28390951f048c05a86358c6a0152544c2cd18b604845344a8786960d242e24a3d80aa36d45344a39815210e251ac0a909ea10e233bc20b0ceb140c0104673888a19c61af845c8cdf337c13f8cc88cdb02d408545bb831a16ea335c0511591185633986148ccb19cc33646338ce618ca307c6750c1d196633a86648cab195432c46578cd619ba326c6710c99184e33b86128c9f19dc32b46198cee193a005c6190015185630a800a8c27184c005460f8c1e002a106c043041928ce0228d62841302941044a318152359a28ec5c90a390b0e2e682c2858b173416244b18bc612c2259c5e3096512d62f184b4895f178c25743ad80a20eb2033c04b00cd146e2e4851a8a471724291451f8b92147a290c5c90a4111b62e5846c8583173416042c78b9a0b1a15fc5cd057d17862e385e0896f178c25b41278796049a516c03d1aad28a60008a3c944b000451a4a21800228ca50ec001146128660008a2c942b00045104a1180022872506c0011431282e0008a14940f00045084a038002282a47bc001140d231e0008a0c916b000451c482b8ace17da3edca9b00a91f56058816302991e062b5826c8c6b187433a8635020911ee26f84510969049e32985bd024e36b454e41278ca616f43c082dd032e0c540938291048d049e41586530b7a1e0416e8197062a370c2f485b9024e060c45a85d911ee11ec55d853f0c220a6c2f18a03118e052c3ef87d50fb523de2ec8197062a178c2dc829b118214e430888f7094a280e4e28a89137315d44dc48f795b209f457741278146194c2de82dd032e370404b81270ca6065c6d94127806e02146f3841b024d22d632985bd0f020b740cb8dc1156a22d431c8a86916b194c2de878105ba065c18a85e30b7222d414d88c10a721844544857315d922d62528639116920ae3f6878184561e043298321062a066c144830b0002178c6b0831b11ed1e063c0865306420c540cd8dc3105609746cf8247049a08ac0008a0d1422358450a8a03016a00bc0b2806d029e18a4320c6750c8120ae1158001143a155c31c8a3c8f03194c16680010456282a329c7811c2a1e044158dad0b7a289411182e08c37002c30d8652944b0004514827914412346057811f020520ae000882b043e088451248b595d22bba415c8d10f011fb60008a248f8b374c58e478180021e043e28a0d04462a3a3e2c781000220ac3e287811672178c2f388b515f62bac111821d04da2c4c6ad83010bc62be458a84a50fda093c55f4aeb95f60c0445a87c50f022ce40008b0115d6086c5124aeb800228842f185e7142a09b45754b01800235a257dc7811672000450e822315cd22d63c0822111692bce0c58096916b000410f8a24905728a41118b0a8f8b1e043e2882a9027043406247c58f8a1e040278ab50332204a3e2c78100021f141108a288f8b1e0400087c5044228ca3e2c7810c7208843e2481d807a35623c0c8b50f02207457d4aed8ae226fa575c24f0fd92ba62ab8b3c95c7179c6e38246959b06641704ac78ba617ea457c04b115d231601b8d6e916b))) (q (q (ReplayFast.packedGroup 6 0xebc049808b00a2013c025853d0d923c4409e84a108d23c9421f4f11974e0ec45d046c98d9a0ebc0258eff0d922e9a786c3af00a200640068f151e1e11ac76d839096df2bd45b78ee3075e128409e8f0c96df3c4c2718ee30d9a2bd40288f1716de152c7878f150d952dbe78b8af508d2172c27184851e220ebc049808b087e1a045b783af00a2013463c812319663b9c78c4f1789c63b8c366805100961b245de4f139dc62bd41d78eff1e192d7e2d382b495eb2bd42718b5e9887131c61ec44908d92d7e0288c3d187e13ac77186cd0d93152c3644af5809623dc27183af0126022c0278b5f07660ed47898c3b1842310c275843f08723b9c1f283f107f2310457a86cb0a5e3c5c6224b5f9dc6012c0278b5516be138c795848b0d9a2d8429686c98aa21b2c76d86c89e5713ac1d78093011610e41f2804b0942131c714844908da0fc45ae804b009e2d540288b5b16c22bd42968f298d9e1b4a353c1a50d4d3c9e2b78051009e149c29e8685034a38943534f2596de3b9c7924bc397860ec45db4f258b963c5a346c6891b16177434285510d193c8e280851c9e4311a42fb46cf8a9615443674f1f802a003407d80f71e3717346a74f159e2a013c028853d075e3b8c049808b1dfe3c6c1d98ce5087e166c13b8d0c9e37013c028853d0126022c675843f0b3609dc6874f1580a20ebc771804d076e0ed478d8eff027a31c40918edb1e293c760e283f91be93c6e5b78ee30126022c0288eff027a2ca465584a1087e3b9c2348f199bea3bf257ac3430126024429284df09462bd41cf4f178b3217da78ac6890aa21a0a77ec09101163bf2789c019001a172c2e4839114c53c461d78ee300a212842358f0f9e1e0edc1d98d1e9e1f345c1da8d189e1b2dbc0288d1d0126024426f8093011610e421f8051009e2c3c02584bd18fb307c11a4b2782d22c9a5f1cbe318fa059c5f24be382d2058c5f14f0b80a230fa784c051009a313c0908c129e0f009c05786349c5311242638e289e0b173c2fd4f038bba1a22780c019001a158c2b0838e9dff04f423584a09dfb050c0e24af595ea0f3a77dc343079d3be6222845c9ad3170c23e4b6f8126024402585e309be289234bc6970d3a07a43684b47968e2d240b38b6e968f05a40b18b46964f01bc59380d48013158c1ee40038012000c6b44ef78ac2146a775c04d00963baa77ac61d0cb60e62779c5690bed3bc606784629ddf174c2ba85fa9dd730147758b57009a012c776c11f16cd3bae0268c0500962dda602ceeb024604946024eeb981a04846254ee99a9e1a52773c093011610fc2b184389dcb0be407d4ee385e23b86048804f009a0b7c74683148d1b3b6c341467f8d1a19fa76fc4bf0bed3b76027804d054e0b7276dc051009e3b66280853a9daf076414a82449dab12fc0c34ed3806e02640334ed1882e0eb2767c0b102ce053a766c09b02e60202765c45306a61712764c17501fd3b1e25e83d519291d4e0ce831c8d33033422f4691819603443a9467f8cf219fc068867a8d1b1a6434680cf0d211a6606680cb0d313b16035816e9d8717442eb4ec18892171275fc60b0bed3af61b18ebb89fa144275cc2e71b0d3ade1b085510a213ad67528eb38b521562308c5810c213ac617e8e8c9d5f17d4756c183030200fc0424eab8a02146a716c51d0a3601247164ea980d60fba753c5731b5d3a9626784a69d4715c427f85589d4315ac03f826e9d3f0dc41c080209d3b0a242c84e9b9a362ea41d98d209d332e0c66983b319a93a5e6638cd70aae337274ac3a50a753a4e26684e69d23019411b4bf184aa2fc2747c5bf08f93a3630285e09d1706ec19d4e8986ca1442743c5610bed3a162fa826e9d0713f42894e81879a156273fc445019e117a73ec0251ad939ee28085c49cf313fc73bc23f0ab539d626784a89ce7114425a4e7183620cda737c2890b2539b62bc8da09cd708fc1814e69815610f2733c3430a5e0e7a732c0a71ca5398e01d80669cc315442a6894c928b151c2a5854312891af62ba89588d6313f428a46ad8d621ab41b186bc8d630d941af86b09cbf0a3c18d4e5d894a0f3a72dc04501f5317e10f8c5e9cb32a440364e578186057a72ac6130c3d394e0c680969ca302840a080669c9f141c2e24e4d8a4e0e6a71cc40f1c71392e2d185fa9c9311fc243838c9c8f02740424e45899601fc0c34e4389f6144a720c291067538fe30285f681ff02e40ab40f981fe003c07c4e3d8ae617f271dc09f087938e61a683ac9c6f180c2fb4e3583d2096a1cac5ab0a290e2e1c58013072938ce2a785949c63027c0424e2f80860fdc716c347071938ae225846c9c530e0c2364e27822a11f2712c60905361682711c6070bed0d262df851d0a3601241a4838c9c430e0c2904e1f822a0b6a70ec5730ab9386e30581b7066d386615182b483bf077c0f085c49c2b141401044ab899e12aa707c5cf0bb5382e304829b0675382625e8dff8b9220aa6fac6090bed37c622f85a50bb5379e0d284e89bcb03bc23646758a0a19d26ebc187033a13a26eac44b095d374e22884b084b30a3c12c4dc781a205b26e1c201057d3706185831c9b670a4419a4dad89fa157a6cfc09b012d366e25e84b49b2f18ac32e4d6d86860ed46b4c39b1ac718f402c4d019b9a18a267cc16900d933be01583b700b1333626281869993) (ReplayFast.packedGroup 6 0x73a5cec08b001a0204027805100962e1c12f8b9c96b705a40374b5987ca18ac0258051009a2dac057804f170e031c00b81611c8a2d4c5a883fd07ea2ec45dc80330682073c1228b90839f073c3094b53805a01ba537c051009628bc50e83af0d97024c04586cb09ea3bf419784391dce353a365c1430122022c364c4f503811a9e016816701a9167e00c800d09822eca24fc16919ed119628d83f38b7e11b209ac3af0126022c028804b0d922d4c23283f3087210fc7738ba5093e29bc5ad804b00a2287409a8b7b177a04f40278b870b3e1b2c2cc8bbf0a521a9a365c04b00a2287409e8c268d4f0144027853d0b421b2c34286090d4d167e028804b027a28742cf8c2694df127c1d78ee70126022c21f8051009e012c5378c3b16b22e145da813d026a14b45bc82771736166c29e8bc31e4e1b2a61dc3af14de127c049808b08723b9c21f804f00960ec45b0813d171630ec2cc8c269877012c1428bc29843310c2504ba588ca2d4c5b7c05100962dba1f9c46516a6014402583f3174a13d45bd4ba580962e9427a8b78974b012c1d884f516f90fce2328b5300a2012c1f98b6f9e222e8a1f9cba508ca127c27783f316dd125627984950bed2dbe025805109e628741d785f700a2012c5b7859d173b09dc5ce4b6f8126022c028804b002e10ec2b5824504fa2e421f9c47f07e512562f68093011610045b7843a87e72d4c232804b07e62d641d8849487e72e945a986c9099a0054006813d01f60af41f9852d05f2347428f8f290d5b0144027853a87e72d4c232804b176a04f400a800d01ee06742778c2101221ab420083f303062bbc0af4b8d84ee2e32356c3af0126022c21d85610d5930863648a6f08ca127c6ad46ad875e1ab2537c4cd00a20134537449f8096005400685cd0b96281409e80fa892b11940258015001a308424f849505f203ec5b04c2188ca2e940258c21044a09dc5cf4c21875e024c045804f0096005c51b8b61116a08c409e8c3b09e6307c2fb843b0ad6091413e8b94971b09f45c64c1d809a012c5b4cb6907622db25d2c46516a60144027804b170e2e141d88b8a88cb30741db8ba51842119427984ef0002014459985f688cb0ebc6108c1d076e2e945a986c900a23c3c0288c3f0126022c21c8001099a04f423285df09063c7a232c13d00a20134250846508f92c8e591805498770054006846901ee13142504c21983a0edc5d28c2118763c2a610cb53184130ee60e802b076e2e941d78051009a0054006813d18f23b9c61584e11966048c02a86230c9a06a40b0847f01ed30e612a8070985713d47734c1d80a22d4c5d28d17187201346388b2900020ebc049808b183a10e421f8ee71856048c09a8caa98570144699813d16521a0c34485df184f3c8478f4c1d80a22d4c5d28d17187204f40268c71002a003427a8cab024630743418689092a3b92341c54b0aa6154434286870d0630962b08eaa983b2d4c5d280511a652e961da83b316a630741d98b53076a309427a8ba5024632ba612cba5023a0ed41d9800116a60ebc0268c21187630940918c74984b32b4049808b087e3b9c6578135826a3c62610c0511e1d2e965a980511e1e2d4c1d983b5174a04f461d4ba596a60ecc1da8c2100a2013c67282771a1a166c29e8ba51a7130861da809301160ebc21f84891e0530760268c7496a72d4c5aac3af00320034049808b1c9210e25a9c3af1a762d4c09e846b002a003407d82bd00320e4466186c9099a362a5a9c3af144a012c47b8b530986309a5a9c6c9183a34ec1d78b53076a2d525aec32d0bed2d565a983e50126022c0278c2107e20ff421f8c4117b22d547338c450b3609dc6154b55809e308400b865d0c562a8c13e824d048a30925a9c04b11ee0f9451280930122022c027801516aa2eec1fc83f107fa10fc5ae834316c214b46ef865d0cce0f3c25184a516a6056478c81869b17147468ec051009a3a3a60ec3af183a13bc028804b143a2894613cbbb1ab530761d78d3b0096014450e8093011610e468e83f9177628942fb8051009e3074049808b087e167c13b8c269a3b04f477f85df1a3934ee1d78a250126022c027804b0fda34ec5dd8d8b1b7b31f421f4d8b80961fb46ad4c09894a302269dc3af0032003423383f9071934de0d184e8826b02440458179026a0702698c09300322b4c639cdbd0ca52f060f482b89777024c04583fb1e0210ea5d9c4c307192e96297868496df00347188af58aca17da360c04b0d822852512c019001a172c2e483908d931b2457a83af00a2012c00c800d16de13ac2798a25174a2eec09e8bc1076231cc5d94d1d88d63c7c661c46b194932b600a800d0b9a172c07d46c18126013c025801915a61aee0938a208d5b1ab435d83610d812dbe3648b6f07660edc02884eb1a752dbe3648af509c613ac5b74ca5803200341c8856707192dbe00083af003200345b784f3195a3294639c46b072231cc1c64ca5827a04dc6524cad89ea32b2639c5671e3d2dbe5b78051002a003469b8d311a3a11ac09e80fb01ee0af40b08c73198534de1d783b509de13cc23f8d370002006400683911bfe0e32639cb230c752dbe00083af00320054006811d16de11ac1c8838d01ee17242b384f31a9d2dbe02684eb09ea31cc0918cac8d93138c77186cd0d92362c36546c996de138c57a8f0d1dc6)) (q (ReplayFast.packedGroup 6 0x6741e783b3076a127c33c859f0c2e1a0c026804b1406024c0458051009e3b9c21f85f70b322f8462e8c7b0a7a05a429786948d0701341fc8c748b3f0ebc1d983b5009a012c501859f18e919e61d78093011610e21e7c2ff075e024c0458439026a0064026804b079e2d140b4819d05fe0d6406383af0126022c30b8ee7087e19e41fc8b688cf3012c026804f16ca282450180510bee16645b6853d0a5a1a5230bc4cb030d0f3e00c83590096013450183af0b3e2da217fc01906b204d41e782fe893f01345128a78879f0ed427a804d18a20ed41d983af009a0f3c63a804d0096280c2cf8be0879f049401384e102d22c8a17fc04d009600645018359141212541d78bbb1839050e263846c803304d400c8121004e02bc6db40198032050c09a807106b20ebc02582ff023e1a341e784f5141e127a2efc1730105127e24f83b116f10f3e06383af0126022c77184a1089211b4263843885ff00640a18135075e0bfc1e78ee309410f3e06380910116012c00a800d089211b426484c70976070433c815901062d1a17fc14305fe122434442ff8286006434185dc80330ebc512814300e20d6409a80930116013c02583cf05fe0484346849f0032120c2ef861716e614b436986cf070611fc21c4617875e289436545df875e0144027853d0c2e2eec2ef46178126022c2798599087d177e09083af0032119c3468a250bed00663468a25003200341c8838d194a177c76d86168bbf177c27984a08d1b012c6988a068c2f013c025849f0c2e14b43658b728c2f1b0c0668ee8893f012c3658b7c879f04d408f82ff82861a3217bc02d093d050e1ac813500e2287417b869715560bfc1d78a2506ae050c08e8a9d07ca0fe454a802d015e013c025861716e62e245ad8343164e18a432c8ef9079d185e025861704ee2dd2555c2ff075e013c025859f16962aac13b8b4c95570ebc54e83f9144a2a5660f8a948d2f0ebc17b83f1153916762da847c85ef0d6450e82f70b3a013c0258b9f04ee2e2a2cec04f00960ec45c2827717350bfe0488df90ca50bde50e807106b2012c54a859b1786013c028853d0b3a0bfc025804f052a089417b85230d2e0a145c5469780960ec4367869717012a561d780930116122c21f4a1d943a0d641da80710286013c64b8a1d06b204d403880af152a0ed40a1811d160208946464a95943a01c41ac814304ee2a5254ec093011600640068439092e0e3254ac3b5193d287609a811d1e0d167e512859e80e304d406380711dd6047402587ed06b20ebc0268a9516ce29d41d98a1d18d12a5609a807102422dbc0258071026a04841d787ed023a031c7758a23143b024c048808b185613d421c8f1d087d01c6025807106b23c440258071009e288c3f683af0126022c5aa83f9143a36f230bc02d015e185a50ecb5507ca04d40258071075e1fb4511859f169e00b40268b67015e13d45bb86178c2e2d6a2cfcbbb0126022c1fe84390876181c2cf85f680e304d4013805506b20ed409a8027075e024c0458051009e013400b861f0c563c3c66d8c6d143a13d4057843907ca0fc41fe8d2317fa0d0c03881cf049a091467e4a6f815e040a50ec04b026a031c02681470d1b3b8c346449589e613bc2fb435980a229bc24a8f0f14de04d40268051092a31ac0908359004e0ebc04980910116005427a843907ca0ff45fb80550c3e18ac037816102ce055c643449586b229bc028804b143a0ebc24a86ca94f7132461e4693851e0c7a24ac3af00a228945b543ff876e2ca21acca6f026a01441ff8ca314f632741ac869300a22aac0258a1d075e024c045849508711a4e028869319650d66028804d189e02bc0278c93018e3c2401383af003200345f28a95153a18b403783e5044a322c31d81cb0c3e184c318835901aa32ac22d838c953b031c7848a9c952b01440b08be3002a02440ab4a7b87fe0144027827719251a4e1db83fd195518d60578125004e18d21ffca6f026a049401383af012602440458051002a2a5421c843f07ca2d641ff869314f6132c25e83f902b22aec1db8b510c5a2d6c6014b51824a2a760138a9c957701440268c0118e2322455d8b5a94f70f94092802700a2012c50e8c1f00aa187c3158b5b04ee2fd2349c0c7075e014402685c90be6289453d8b29149e061c0578169164e0d8c34943ff8126022c1d7843f1dce10e402883fd07fe2d445b5cb29076e2cca5a8c051009628742fb8599050a2d425acc09301160ebc21c8a6f00a204d40278b5917da0ff467083b719d52d660268051009e31640578093011610e41f2802716b618b448f810496a334d41db8d3c952b29bc09a8125004e2d4454a449589de12525a8ca9d0c952a562708a6f026a04940d4809102c20054028813514de2a545f18159097205a41d78b51177630041db8c0296a30144527804b143a356a54ac16302c202440458015001a020c26183f5152a2bbc0ac4a9580a2012c50e83af152a1252537c051009604d41d7804d17462dac0578a6f16f6047c081891f0c962d6427784e1009601440268b6b023e28bc50e81a902d212545a84b59809601440268b6b026a2e8c5378b7b015e047c0818637075e012c0288b7b0126022c21c8b59170e00b40198b5107fa2ec25c3c3e50c56012c028804d16d602bc0278b8716b62d441fe8bb107ea2e745dc8b910682) (ReplayFast.packedGroup 6 0x3e960f48fa49d2706947494fa585720acc06385ab1f4a11b27e1c1ef03fe00827e0c2fb1c153efe26787628c5319643144fbd9d0616441278f9e9f7712344204fb99cb226b230bc07b0c2d3ede0a4818095db01145764e4b9c96156a7dac3cd07d93ece1d28c748ec312443b04fb199e23b2c2298a870a0e0d527d7c0cf16c53eb61858e5e9f57078c15f4fa9819e0ae27d3c48d11ad3d8e1478f629f4b0d5c28a4fa38ae63e7a63dcc7b03012d7e5af85fe9f43153c2c74f9f89fa156a214c011003603ea20dc41b0851233602888cc9f3b07a41594f9b834a37027ccc3631df13e5e1b28eba9f2b06040c1803f01f53e4e04a84389f23114c0fb4f8f834a1bba7c6c0a9038a025421e46d58ba21b527c5c4530b893e260d284e49f0f3d6c02181849f0b3a7c28d4f83843614ea7c0c28f0b213dfe2fa81809efb0f346de4f7b819e0ad210bc2170a713de64c4898d1eef0a3c2b985929eeb17b419d4f7388a217127b8c41107b93dbe4328e0f10cd3db61ab8ef88427084c29d4f6b85de36327b4c2ed1c3d3d9e2b08f229ecb15842914e958a023a527b1c1a5063d3d8642588410ce621727afc0cf0e893d7626684e29eb706040c2809b01093d662228d449eaf15cc2c74f55807a08c273dc5c91cf53d4e10185229ea30dd42904f4f93522684736899a9e9b26bc222898a8cfb006433e4f4b80d20fba7a4c4ff0ae2156a7a3c09109be3472049c08b012610f27a2c181030a026c0e24aa5954a10127a1c34707b93d061e683e896a30f345a84f3f842a140429c4c598ace316279ec5ab0565168e2b985590b4617f279dc4cf09c53ce60358c389d1f0a3c7474f3783c6147a79ac5010a3d3cce14785929e63120c4ff495384aa0ae21f0c34707c1250e4a9854d0aa6250a4a9c9e50aa2254a797c3831e5b159c28d4f2b899e17fa794c5050a353c9e0f48f1488cb14242e240e581ca119278ac2b71e2a1452792c50503e21472790cb5f0bb5377e2b08dde9e3f176c2e889d29e3b173c2e889769e3314140fa851c9e2f383c4394f1586ae031c2364f13890a1dda788c049008a11b2645cc8b13413c3e2b081e09e1b0bf414d822e9e1723bc784ce0f11d93c0e707898c9c7f0a2471f4f0186c214421cac39505653bf61b2845c9dd310ac75c4ee780920e42563c579158d3b960678df09db707a47414ec1819a1c2a75ec5b30a6d3ae620383de9d6b0d945ad4e158a4614741c38e149d4b0a6c19a4e8f83460c7a733c0cf0db939860f48b9a9cb3180c57a4c4198820ada724c36308c538fe0ce831e9c6f0a7404b4dff8346067c37f483d907a383c41d4df987960faa5dacbb50a2937962e885da87db0d946d683ed04a625126efc1e1164536f627f85790ab136de02080829b6b1ef470787ba9b4b383c4774d8b852a09b26adc2150a7534f600980829a770a546754cf981a233e269cc36507d134d61a9850a9a67078c1594885910a220a698c06904e52d6e5ad846099f30d942314cf781a237c2207c34d081e0f72675c1fd04d91abe00c86ae99cb101c21f47678346067c3b34ce1834213a2593c02101ea2c9a396c72d0f4533262a885dc998702fc23e4cad8a9a153c4aa4ca5898e0e146f24c9f85d60b7a64ec0190d6d1a9600c86a48d6b006435a4c97818e1bc2649c1490ff1323600e801301f5322e70789a2885310a404b4c8988a60082643c289063d31ee06382b498f30a541394c75842a14f2638c35708b931a60548182987b034437841e186a630f20e9c1e103a6147262ec30b0bf931661bd8eaa910b383c4424c458aea3692620c5ad08bd30fe054843e987b0d1c28d44138826161261dc37b170930e60d1816e985713ec2a0851097031114230499f85222e024cbc99f0aea265a4a6c5730af22532613c5730af2266260ec0d1019e1baa601c4550b89300623e810f09412fd62228ea497db115408c847c97cb275426789c297c7171c71b4be18b8e38fa5e1c57113392efe18688c2977b0a4413946c38d86254a5ddc0d108bd2ee62d582b4976b16a422e4bb38fc203444d24bb18aea36825d2c189012d2e7e0f182b8973b034415a4b9b81a20ae25c8c2ed05bd2e260d18b87861a0c725c2c1fd0a452e060fe82728e5b0684396468f80321a3a5bac0d108c52dbe2a78ebc8db3069436c4b6b877e11f25b4c1a312392d96185833896c7117c5adc5ad05692d66641847c8d4f02c43534b55805e30e25a8c5731d692d362e58ec09697150c7304b47805a33e22ddc0a90b752d160168b5a87c71504721415b8bc6057400e815b012a0f8c0c986528d83012c360804f04ee2832071c0e31d712ca61ef83dd08962c9e1a3846c9647101c1ee4b018bda2bd617885e09577170429d4aab856616b422e4a9d8b860b7254acdb500ad289620c8a1d8336137a4a5cd231a4e155c67e494586ca1ac24a0c7750e960d943ab46cf8a9e15242a989e08d971b0c4a8857112ad1b0e2ba857312951a5e4cd836512e91a562a0854f0a9a253a346c947128a250217fc02505fd1a0e097867987923b4a2cfc0991991127e22584b0879f065407f43598a1200820ecc1d904890bfe72c8054826b077c1254071898a181c57a4019809a012c00c8a0300e20d641d7813505fe28243658b6285ff0ebc1d9849f076a01340258a030d96314209ac2ff00320d6409a80c7075e)))) (q (q (ReplayFast.packedGroup 6 0x3960e9842b03a616ec26585611e4a11040728383121e148c28d85bf0b8211b406f8021009a024418a8c7281cb03942504ddf853a08ba64ac11905b931ce70b82da9803129477d410fa02e300a072c1d309961584087838301c9043e0878813993a006470786b8821f074c2dd85611e4a043c28d85bf0b82140c6398561021e146c28185c10b7e3c940e985bb0042036440985610a3616ec0a88503184a107c3378c0098e7008406c81551025300626f8c00821b043416e46778b860b6a087c1d30b7615847928375004203642208455021e0bbc80b82db122e03122ddc561070e3d4a220c4cb0ac217243048e25088217dc28d83fd07e21b042dd865283a7158433b81d31a75026604c8084921f140c1bb851a904f12fc64a46b58a461474281838c8d430c3441346778ac2172448786b509923d6c33b8c250d42181c2d0857f086a4104787849700ce388c3608c730fd91a8633b8c25121e11ac2e485610d6a13248368f5b1fe919de79485611e4a17242b0890f09921ad46ef86a1203e17947ad844f2012148c28d846d0b82037c33b46a180321a82804c6b5121e17242b084c91bbe3d6c2358ff5890a38c483081869eb71584716c3891ea5377e7128e2d20d91ad62b0829b1bbe1ad4794c47f121d377e291851b0432089483346b5921e11ac6ef46a18d4a1ad435c86a1205a1aca6f5c2df043214742e082da9bbf0e2414e829b099212140428f5b030e06240e2490f8ac2243c6128ddf1bd6181c2d08e2d884616226f5c561121e3d4c6128ddf1c621724291851b0b7237ac80f85ef20e615844878c251bbe407c2e483491e523d4c291851b0a0616e46f585c105de3fac71680d9004138b61778feb0bde3d6c33b810d02a20c5416d4deb8c12388c80f4ddf8ac2243c28d85c10a460a6c10c822520192bee321861e921f158448786071bbe16842118afb0b1133360db8ccc9bbf243c2b085c91bbe146411382191c5a1aec7114ddf921e15842e4851d0b72388a487cd7b06ae3fd44879019011a023c6f58a3920e2061c0c181e3018e057c6ef84cd206e138c80450198ac2243c7fa83491bd240648385073a0c2418a838c56115f6407c2f285c920da14742e08ce3007a011c11b818705de4182487cff5053a37a44874afb8ac23c8c28082150a76080c57d490f853615841a4890f04060864112838d068a1284801900520df066c18a490f853a0a6c2b085c90a3a16e42e08ce3001a00f4023890f05de045416d8ffb028d243e4878ffd030d243e04b890f030940de7078463206d41b6304901b011a06d404f8910992b3fcc25a8c95032a025a7fac561069217bc2f48ff52036407c0458f230a0239ec10a853b04060d1480b4ff58ac20d2414e8ff52033080c80a90189feb0a746f4856120da0d24791851d0a0640547fa8ed120053fd62f7856106923fd421c8b0b1c4e3ff2836c5ef0536406c0da8a54a0d7029411a5069862a06340c98182a0cf170480650658312057a831c187030602e472d50619ffa28e282fc04701f5417681d8020a0b7114c1aa5059849609c2776c23f0ff1134e2698dd2980b30145bb8eed16ad381e7038a14a0af22042a58848a0ab08e40a48306a0a70ddc226846ca0a3093c58e4cbb8ac214725f8ccf517e232ea6efc5610692377c7f94c018a0a3002826c5e32099413e1868304a09b405c7b94fe982aa3fa2488c5f71222060a787cf0f07b93e4e0468f92a03f406c80f85a0a097407c80d50498092146a823c23f04ad37ee0c9815e8d831b040c181871b7602e46fd80470ca641161a380209feb132c25f85610a3a148c2d085031af602ac21c838d012a011c7fa5043852e092c136503d91061fa26ddc01f0036178c0af8dbb012a2b4e56986529f23172481e85c918063e42820c42b1c6140fe08d82dc882b10541d6502b82a206040c580c49e8f40ac4124c018b7e30047a3503d854e17127a3c1d71e8e008281dc4bf08b2055481d8f71096940ee25f8ff309620f740aa81d6a073054c258501ba036168281bc8ab1be6216281ad0170b8940ce0138056a06323b418688aa81830b7406085c4a05f023418a502d861a39b2441c82d047e220a815c9ff047e2352814c51d0b820afa813c0dd0041409615482ab0041405e15690169fd7013c7f5502385921712810c4710b89407e0478588a03b11447f9501b881a10e280cc38d068a400a80bc2af004140562058438a027181c71190118b4236666cc8652a01f17ec30085d311920c344894ff99ff23d120e9c1d30495403616c82dd032e0c524b4c969079a26c2805c455055e1712804c4631319388e2628e22959b289456684dea00f18046d089bd099e2742802c11505bd400e71384a0a0030c341814fff817602f42e24ffd811e02540e24ffb831a0c527fcc18f03013fde2658c629feb057c0bf4ff3897e12ba7f8c0b903053fbe1868bb09fdb174448a4feb809a024418a82de9fd311642584fe789b23f9608d847c9fc7131475f4eb789fa3ada43ec5430a9a21f27f0c2351cc608ba7efc54513e93f761798e0a9faf0d947eb4fdb904607a44434fd98a9e3ef27ebc36312453f562a085711f793f4e216841d012d3f4627f855a9f9f182414f833a9f8306c47e04fcd8b8a0d662838358842714241094fcb80ca08ca7e4c551127d3f1e1b9846c9f8b0bac752c6091d49) (q (ReplayFast.packedGroup 6 0x219c4e489c5101a34cc7b3480d8b9e219c4db85cf101a15445ec480d8b9e17444df8edb101a10c474181e321c127262e789c90ba226fc10a85dd0b9e17444df854d0aa626dc74a89368d8f173c15385dd0d8e27242a689b705ca370a363c5cf0ba226fc363857f05ca0a9c10a82d905ba420408c8bef1f86377a5ecc487126d2f5e0fc90a297ab15ac1394857803a004c07a47b9819a033c3c947978f72033406787968f731ee40658856909f2f543da80cb109d2f5606680cf0f212f4e2038db097a317b419a46778cee11f25e6c19502bd2f2e14b8334979315942b5843a96970a940f48eed047e38d40b382b6968715c42a4858e94930d5c1e58ff6919b0084227837321491a562f785ed15061012346c5ef030d0e763468b4b0d2a256212ec39d04ba2f221cecbd104f22f5413b8bcc84bb0974055827717a109761ce8a49009e0e7412e8097081a09ec5ed439d97a22f645e4839d04ba14a42968bdb119a2f5a1cece031686442c0288bd7076a2f4c1128bcb0052016430e865b0739442e5e4910b050a2f6a885c25d179d380e052804b04ba380c88b91149c07380c5ed502388e2408a5e7c0ab1c052f368868bcc979344645e64bc7825a37625e2c01300cd09765e28bd104ba44445a14bc5978e292613b8bcc8c77166c21f425d978e2f3412e9113031a065c5e48123178909765e38bcd149218ec5e5827704fa2f4412e8bce94932f1c5e6861d1b9a0a0c5248bd4881f0fc42074bc7978e2f240c6911c978f2f1c8858123178a2f4c0cb821f2235442e8858bcb222e2d0c01480550c3a373488e8a49831a065c0c98bc914922f1288fc4c108d92f1e88b8b42949329245e3511ba2362f5288ecbd52232446e13c8bd0a233087c5e9511784462f4a88ac2851799444e1418bd4a22308ac5e9510f825e2072886c2cb17a53d0e1f88f42a217086c5e9510980ea061a757c5631d5d441e15f8d87008a03da803c5fd0b9e401a768c4491da12efe5df890a88df11bc2e2483b91da1ea4068883a8eb730743ad5105a02e0b6a81cc4bf2071440e19f8e4c8d2f1a5c4f04add967e2ccc2978ada872701241c940fd808e03f256acad50a5214b459a4ad595ba149c56a50cf89ea1282760c043219d1ede003839889e313c451c47958dca1edc0678794983b3074760879aa203030c0ab50ff814a3c3a87ec1a5170d43ee00f83909d0313fc74050f98346362287bc215046943d60f190a29be337c406390f084b301ac11f8258a1e701ac068816ea1e30b946c350ef81963c824cfc569133d43b614a85a09a9f15ac6a750eb85ca0a9c6e150e9804a358a873c165035143962358390a1c7170416c44b788a212da70ac5671c29438610a82950aca08bc11882ef1da609ca1f9c4c707060fcc71043d587aa135425750df84e2027404150dd8a0a07d47104a9195222a8a86dd0db10b121de0508e6290eb21f443a854710ed436e1b2884c83a3072c0e882b280b7016c31e8b90a1b30fd404f84070875435e31e805a95af0ff456b50d58f9a03444c550d394de29fa868c03d1535433e2e485cb153543362e485c70b96431a865c5470ee9432638481e90eed1eee3dd80cf0f31431e4c989a50a82266a4c8c5b31ab5263e2e485cb1322151c2a6898e932317242e589910a862662862c77d019e21fa768c47d09023b42861c2f31d49430617e8db2a17f0a248144c5b8b96316a5accb59096d42f611f8d3ea1773ffc01043cf879e12ba57cc01115f142e601f8088a16f07f485ac5690a3942ce05081c0821f043c01050b1850209f413a8ccea15f172c2f184bb0bed026601b8098a15b2b4c1a38652a15715cc2ad4f298ad23ca2854c4190b09429e2b38522a14b132423650a385ca33a2850c2132102008284fc2eb066542762518158a13717dc1fd8c1f015610ea84cc3430735425e0128056a12b023404a843a9e87101c7a1490780d61bca3e7c1570f93003c00e838e805f0594017806e8f5715a428d47a58f921b940d287a48edf00e407d473581420712375c6eb120e1cd40d087aa8dd71bac3e7819f0edd1bae0d281a30dd5424e1a38f70a1231584712508f9da608b2846c56504d9422e17582d905ba08d414c8beea113420480b8d8ca10f14046adc3a51ab542162bf8538a1070be410082bf0b8217842f6851ca103141c1d4853aa0ff03c46c3507d8b7e12c425a83531ee119a62f184bf17c51346268814f0c8619a283dc29b20f30bac83bc215045d41d611c8b1c835b06b41898332a0e708048364d95853618247b38d94a0e30bb40d8833285c70b8c6c3506d85c633a2814c4fd2052144a71dc3f51c75419e0bd85f69a03009c0588163029e2bec02b4b9186860e62564c0b1029d0ca619485f68d9b2d1468088d0893f12ec24f40939592024a35fc8d1004e2a52357c04f009a2e4234dc2a506091a06830868109021aba340c6bf0d363b8c36686af091e3b94340506185ca3b72820c121023e2df281bc04f009a40b62e082dc9cab395402c50299f3e078c11c826ca03f159430482970b41406604182729fef01fc7fb50098ad22e12710c5671c41134e25c84d29fd312fc7f44f198ad23c624a9c953063d3fd60238d7b01ed3ca60fe8f229e1f00e40334e178a363c9474f4699808e0e322ddc0cb05691106222869883a702542c240e58ac2039410082e52051) (ReplayFast.packedGroup 6 0x144027804d1892313c2968c5080331ab400c86b31dc600646f286b68d5b3c148ab8f0522aa1a9424686ad090e1a2468e8e930d013c16352915500320144027853d0ade1ab468e84cd1e0a1ae434584871f121a028adc3cb15dd45661788feaa2af3b8c64e515585de3faa8a9c07f17a91aae028804f009a2a7423e46a58d4a1aaa354c5710b1d1a96352848d1c1e1aa28a8c93d0a9e27620dcc1b906750bd617a914f81d6361a546c41f1519453659c826c995b234c2a7889c9287250c4f38cad13f5452e2f5833aa29326d426789cca28f01ac12e5145849e2fa28a1c5671e454506227846ca27f0d941f7410f9f16043a32ec65d0c9e0daa89ec5e30b8a115e22c8456a27706cc262818088af115c0104afb95922bec8975139811a025421f46258b96189285dc04b007242ea89bc1e91be544d6411882517622062899c7970dce0344383513193f228042a089ee9dab3b540bf512f804e049402a4e9f87663a7a76aced51b5538d6055843e9c4b38d47124e9f9ac200ac86b47bd8ad21ef478c8e9ea25b052425a849f08222ca2895c2f1181944a624886fea24f103421f5123875a3f9260ec1fd052a3d9456b827290b7163418d47bda246146a3adcc1d0eb61ef4065885aa24b046406251238cea081c2914f859e323e12427c1ed03f600823a7c84f0e9e034437e47098e12383c38547bba2461eec06680cb10b1448e3ac86e901a21c22890c5c10a7144761af846309d205a41f7511b854a3dea88ccc17208231423b5c5c1055e3e12398c76b0e62068c3734b6993b22da43f0511783c637ca88ac163170d444e0fe8f64a22311d46418dd2a21b0c3434d510b8b6e16f42e1813481d3055c25a40db81b603a40104165899205926cac5611b2940ee00d903aa1db0efc876463b815618ea61dc56b187513c630484f0a19b13843634cb9815632e25e3c18b178d3f1e2638fc69c0f372c70343d589720f524c7c98f2199440e14b908ca1f7009402c4e3b880e38ea564c163159106b617681ac9bab12ec6ea428182ee0a025ecc3c917b136ae0c88daa95af027c56b50438aca410a807cf05201d209e228882681830abc0604acd8aca416220cc419159940ee007903a9ee7178c7b94d3b8ad234ea232c2ad08c90d3e1a2834f08d943b62048a349fbf0eec58545df8136177a6c1c0451b050fde021834707ee0e3a269c3bf12e6134c5854b078762440a442c0ef01be0d62382c345160d15de3828884851b0a342bb85909d7315bc79f486d8512165241cc5491e3d1c1675c886d1fbe1c1441c50e58aca316a81cc299036a0cea6efcddf203d3f7e75888849d0f17247434fb78c1242ba254c4450ee612a47d5c0c71f6d3e461758e1a9ea714047104f3d833e2e1a798c215193d3c7e2ba858e9de717247794edb8aca3afa75cc48911093ade0a484d28e0b124427481a50e093abe1ab8ea89d2b0e0c6124ceb8ad20a446754bcb8c122f2a738c04921f6082a721c1e91c8538d671a89f50af227ea71ac5730aea27c2712c9f9140215c44ff4ca9995231bc0918ba88c77103431d4e1789ba40e2701c5090495377e2068ea51c1602a4729496988d625a26e1c04721c9029e05381c49b63011c2358d7b01f50ade15282b699d3324462b812317050ba61748ce89a6708642d04d0189f63a22644c2a71f2131e679e8512982b15e47e84bef878e0e2a5f3c54f0a9a25725edc4190b112a2e0928d0093af170415782ad1d3e3bda4bbc8570a1635fc00880f492e3180c876437b86f6429a0aec4111515055e0ab815d032a12ba4b4c047191a0e424b2c06904a22fc2492c011003603da451c04716791e5615e8e5a8e071e5445180cd01a21c0a451c75501962152408c2ed1ce11f7e1d987b28fa7011402081848f67358c5c8479b842236323c2c23f1e911b3e05e8c8889e3159485743cf879e39ca140c09b007e020a0b2c4bb098e0594140878509e20f3424189ca89e3131c0b286cf08d212ec2608483090a12043cd87b31af213c23d9ceb913b61e240d08c15019610dc7ee88888f37276c69b89208f0b120c4be44ad85d2361a140cf3102cb1b3c260816513ae1214670878482cb1b3c23384c70bea05942568481124a17742a8828112e112b625d83cd0f36130425d84c719c225a20b2c6cf02ca12b424084850e8d12b624090ef08d243c4424416582ca131c23384ad199225c2256c4c7097625942fa82810bae1694256814b11450a062a5851b0a0225da0b2c4bb0502059427481a10f3712143b2428189820fa41f5836100d6273c40884c11e523c7a0b2c3af0976119c26384c10bde17d469b879b0aa6152c140855109f216a428d8165121a27b44f184851c4a0a6c3bc857f20363ae40d084f1013e2f9a140c55f050215623cdc3eb02ca16942eb416589d205946a246cf8fbe1b3c24087ae8d9f1b3c24187e28d9f131c3d986cf1d6e1f4a367c4670bea148c0f182010f36120c6a187e2873b0e743678bdb0aa2152c4ef4bdb8d9e27ac28686cf1fbd2f6609d90fe9393159475749c58aca07ec63c49b79c2e3c9433a8e9f1ea5050e1c2814285cf41b402282e281cf0a9c17380e7058524de15382e71c3d219e15382e51f56144a363c6c70b9e17444df8fb30b9e219c4db8cc9126d219e2e785d11e7e26fa406c2a705ce3632363c5d10b9e169c4d889bf0d8e))) (q (q (ReplayFast.packedGroup 6 0x2a842a1805f1c1e1dfc4ce8ee51be22202550c48f150b017c2a1855114d7383c4a849cf897217da4cac44908f9243624f841110f9054e0d584bf02a63ab2484c4511c2d090e00f824289ab10e451c84d48373182414f81b9012d1f3e0e287cf093d21f622584bb079d21ee2bf890889b30c4c26c47798b96178c22585c48a671aec70344d988423b72070c0f301c111e623b8aba835b00540c3405f90fa0854840806300be0bac14d8e5316e608bc87b803b0d3e082c16c82dd0a12084c18981011ab60eac04b88771b4e452c575405f835a3a4c02f8e0f10f5017e02f81ad1c1e24320b2c5f50bde168202fc87d00be018c0d68e0f0ef211fc772899480bf383c0d689cf10fa018c3bc81a5042a017c29e912108ee322202fce0f00bd04062df84790a75017e43e81ad00c6085402f810114b6273c7cd8778820308542398aba80bf149410a908110fa15fc0d689cf00c61de40d281011dca265426c805e82033a2c569811b031a245c5358aa1150a04043368db9041d017e22485cb0afe0854840853317da3f9436b8165012e2c9c02f84190462321e605846c89b306b44e7887d00c61de477289950892069410a90810b7a170415782ad0d3e05942e58c87083211b460590bb046110660248f54835b21f410a83a51f6606b455d8ee10832025c219887c8833136426e84189dc3356c2df8215035a0e947f28edd8866025a031c215022a0bbc521900500c601841198ffb008a051a749c2151d2506b62bf83a30a79018e175829b21ee41e401d8215021a06b40318359210a025a749c2a705ca403243dc8490aa221ea4e7cfc9139d2656497855113291de63bc85510e8d38ae1e58dd4921b23842a8890c97cf066c04b49999c1e27da43ecbe71c5617541ce85430a9a21f4240899890fb15342a1848f0ef63b946f8887c97cf1754715855117cd3a2e18a8ad29ceb1a7c64a80f49ccf121c1ce40e181c2008226ac29906650436157810c87ab135425783d507b22c8a715ce2b0a8e38dc2a985d517cf2f9c31f8fb29ccb037c0064e53854e0b8c71f80b705b93926189809681cf07fc0734be79c1e2f9a71fc68f20d938de70789e29c57383c4f64e1588a62ad26f6c1bd1b21377e5ce892c837711140a58e74803306ec00c4d8b8aca362a6e8c23f1f452ef6148908f177937063058e8a9b3f15cc0484be792922f9c4ad4d8383be09226b3c2fb16e534762248ab4818b03140a18020993b12140e141bf811e02540df4017802e0612644cdc105c131467228e3f22a531261198c49045d313e119822f007a31260518066988b03c487842679da6099c1184c2b8cf6399a60bc299012d00360069140974b00345d24a8d801a2a32609c00d2279115e0068456821f00340874c0b801a360a427c00d109d036e00680da8f7b00343de4bcf801a3e123b5c00d0ed52216006888496e700346ef4b27801a38da4ebc00d13ad1b3e00686ce86b300341ac4ab5801a3f32521c00d211128160068dd0936f00345e74971801a394a466c00d1199209e00691049027003481a4675801a19d236bc00d21411b560068a428da700344db46d1801a4172362c00d104d1ae600690448d6f003482646b3801a3222357c00d20491a8e0068fd28d3f003480b441b801a106a34ec00d1f9d1a3e0068fc28d17003470a4689801a2c9a342c00d1cc91a060068d9e8cff00346b3467d801a2ad214fc00d053d07de00681f6812f003404b4021801a0082227c00d089d19ee06880cd0ded0ade0a482390ff103ee86685da81d70a448a940938ad601fc1384091a17e1642045c56512e101461858304809f0d94615404d925a3f5c4a3404b83461cea00cc2fb0665005e8328186802b00340769026801b006400682fd1dc2003600c82eb20c20034075808b002a03ec40980510d160064148829b009e012c00b8233041601347758331036e024a045c4811025013681b804c80a3006402882f31db90146006801501d603d400c80510d123274175809101163bac24381c080a30adc075867d09020adc07580510cf50ade15b8e0f0d3d0ade15b848121de1a3a15bc0eb00a319fc790404d8032013c0268c9f06161a2c14d80eb00a214ec34241dd867e0da2075c1dd00320bec027804b046603ac100869d03c61a0406382b70d451a0600c82fb00960134340814681d70774345801905220bec027804b0466003400b86d1041603ac24786b681d7006417d804d00961a040a380c701d639243624681803206740dd84e90d011aae0dd833683bb123c359801900a2013c35790370d560c2c29d84cd03ba1a2c14d801883bb07742e786d483bb17fc35c81dd0dad1a2e027804b0d1608d2359c2fb00311ab62b186248d170bac00c46878c1637b2342c6890d0e1a2c62286848d4b048c08f8a04838b12ec7154019803245540e286ad1bca1a1200cc019090e1a946f38680838b006424091550d5a006436991590d121a94048808b00a2013c0258c0b1826305c0e286b302422dec5b9852d2081305e24380188da712343694c0b80321234605801922aa1a943448c13834a304a605c0191816304e2438680981702448aa808b09c207147f5804f002a00346098c491815304e8aa8091011613840e28feb00a200540068c171892304a60bc09122aa022c27081c51fd60054006852d182e312617280fa8d67) (ReplayFast.packedGroup 6 0x1a540e3833a819b1a3c875839d20da07bc15382e70e760bcc17a8b4d1a6a142c1b9869504923ecc19d8289019a16044a540cd819a36742ca89fc9cdb278473689ee9faf16047eb4fdf85b20864199473b8e7610da347c68f20d93f5e3618d268e770a6c30482f306761cec09b82e28e771824179833b1af228e239cc7390e8e133c39d4c1f898a307a7e9c36313653f3e2358ff49f9b02ac7ef4c07a23204940918c0688df11bc29d4e15980638540104fc9803a0e4203bc40500ee10fa708c4c909960e2a5b6d04116d90f661ec809690431e1c2a787768d97208470846c38d961b0a7e3c4c7080938d671a85290a5a348271accd50a4e3372683c047072134166838d0507662e622b6c4950d4615b26f6c4091c692536013802504b91b2e365894c9b23182c6f640819b9e364404042a988d60dcc1544fc3870610da312c5670c490d562e083549f6f15243b8495b8f12276c0d087e2929b25344ad4dc3847e201a4a1cd2119ba14b469340cd9f6e11fc83987830fba2684066895513ce250c1b18c351a32011c6e1801d01ed3ede4ea87dd19c21e0a7d9cd79187d3ec61b18f9b88ba16a428846c38d86255a62ac5e3097e3bca18cc6750d3e2d3214fc31911a23152020c383053d00361f98383098e159c8298aa50082003486e8a8299ef159467b4f85826a024a67bc295042a33dc1394f55a21a44543784f2f87e60e0c86e8207001937fe33a87aa9aff0e0c0e24c2b933207dc1ed42a985520b0247fc19f0e5921b607780df0ce91f2e43691528f4f35fc07b4797a2661e5c3ab478fa1fe0ecc5d3467b8cf630ac3c746d99bfe1b623b3c383214d1ace71086b307e51cb63d381a50f951b8e37187670e5a23fa154c5c30551085e28482168c0b18148604d2d803a40ea360c5e90d8126662818998889b11347e34d2b826e05e423480f892cb0a9c88347df86be0fa23e3c02b0fbd1e8e1448964879f11441e746e38f461b8c0d287c68db31b643c94baf802601f40238aa4921b34b45d783b31a5503fe43e83dd012a03fc48647cf812a1f3a790c5e308a22ad2347c2a705ca085416e85cd02323ec4347415d8ca625b40ae847c85530aa407081430d5d177602f85dc9e0b13240c04153811a054a4fbc9ed0a8627da723c2631c8d3bde2b989e29dd70df48044ee9874a1b5a772c07913893b8e8a682309dc300440f690188d1715943459102853f16fc14f86749bd337a40c34edd858a07fc0f78eac858f133480e42c5857e0b1c07686ae802b00541624ead802a1abc1604e9385f63a42745cf930da917561c185d49ca7158c7db4b858aca0e0c5c24c1d8aca307271bc68b04d9389e2b790909c2f026c1374df182960c226afc56b0c4935662808f2e9a3b172c68e4cf79da608c2643c09f1b6d2f3e22484bb095e12d43bc84dd220129ae07c825c81d312e4074435986b214e24e9c21d04520b724ccc3751e59152e11b82cb04610f6e2b383da80bf017c240854a9103052477645d58992159c71490a701be1752031c457095d017e02f80630d6e274c4cc854721d6383c4404a4385d60a4434349d78ad23afa4e9c05f00c61adc4cc854713a6383c3bf8ee513392666031805f0d6e37944cc49d3891e152e02f80630d6e152c2a3855314d5152e707895b0a9627da43dc20303e200823eccf231e4a080c01046b7842a3b641d585851e7d1ace281850501c10b0e2b48bce80c7018c24382c308fe018a2eac90f0b92146c2df85b9190d0b0e031805f0baa0394359856108560b0c35b45338a66194a359c50110f61584215843506921acc04b83a91fcd0a7e06f90a480c7018c240829e8d3b01941778236877b0054878429f80be018c21385610da60a7c4eb801d20760f0c08c8f6518e610841df8a1d17d90a7e031805f0ac21b4c08c87d90d3a0ef44eb829f0a460d5c70785db0b4a174422e899c853f31cc707830b0dd60a7a3ecc48f00c51a7617584d989b23a921dec063210e017a14fc5db063a3fb2088c2ed0626044416f41b9877a087476c406380be17540728063053e1a7470781b90fb237944a842c39e4a0b9415382011abe1474161850301c21a6248ac7a5033e068c3b4469d85d642447c9840d14721a723ecc54b0fb234dc4e946b79c1e415c35b854b125e33dc3d746b7933a33dc3ec46b38ac23bdc6ac851c8d1736dc13744d583ee140c35943db8a460dd4345429f853e018c2ea805f01ca1584250890f070638a4853851b0cde0114519867502322fb41ed8c730616383c375831d03710f6e5ed9090853f121402f80630baa15841ed8375070e1a7c79282ef0042387c22a8d5d053d0f6e08a806300be15842ea90a70a3616fc2e0850318e619bc14fd00303362a320dcc9150a962382031c5d500be06e46128f67009214042b085c910f60a7c03184a1121e112435b83db10261794856902f2036019c10a86ba853f30941c18063094106e66128f67009214042b085c910f606e426a84a1121e112440990ad06260a7c04b80a5013e381a26ac4851ece0bb461280491486140443d85610b920e341a483a91c4e3e4c26a84df05a23dca0dcc50110f630947b3804907060dd4250869f05da387c18981b89aff35fc7ff4db9852a01c42b285e31dd2404a644c2a7220e2a866bf900a80bf379402f4a858232441a02fca8500be38da542ca850902)) (q (ReplayFast.packedGroup 6 0x3cc34b821903de02f42b182a705ca2f5c2e680e105522a3420f8a831f8e046c2c48ecb1b7e0b6a34bc2a705ca013c8064201809e2f5c2ee85cd0b02389434b90f12146078c10081ff12b611843628b3d073a075c247830d15661e9a34bcbd7054e091c2ee8e250b0202f42408697073a2d046818b4d104213e4433469784021aca230c8c911860f8c46943e19a3e1e3c68c43d98ace170435783870a410f3e1448d3081db207411840bd817a123424480e79cb210da06ec21d13ea019a05ec0bd214607bc0f190f101da031c8758c4501c60a9c2ee804f0b9a039c230843301ba0f3c1ec82e70da10f664ce89a2879f40c47a740e7809a1a5c40684a0817b02f42f182e5054e17341ec8d8721d62a841e78d8d0422039a1e7c2a70b9a24944f983ce87b302f42f182a70b9a21f487840e987c21f2407440bd8f9a123c17290f107b21f3402790a303fe03dc05e89ce8f9b0b945eb90eb21e242e44f187cd05ca2f5c87890b921d60f6415385cd132e0ba44b28a85043a08645508e0705b5265e1538a8505b91f362ee90eb07b2013487a869687b3120424182e5229e013c5eb85dd1b0e031c87589a308fe265c51083d90f9a2dac27d8b290a8a2d225b5c8c90fae36244de4b2992aa248c7be8934809b184402646979652268a230c6c50d2e11825b0cbbf13dd0bce11a82f3062a0b625a4cf0112ce1ec445090f912c52cf610681f885eb0bd44bd44618a2a16a427d846113351a5e34b83e313f625ec4a289a4904320844f3487d81fe3b2c43e4b298a2a1ac427d89f0944328843994aa584ba2d240908bdc94431bcc3a686e91e721db24adc91d1216256c48949fd95f22a1c28549978ff61ea447189971d8927de552803f150527d681782d893e717342f48c8893c71b3c851480d9ee634d457746cf83de013c2e68937101a045410c821d1ff6381c0a38aa101cf0a9c02785cd01ce24dc08a906f021e1b3c010835108f90f3e7b98d35079d273e1538a8505b641bc5b549bf861a401a4d3c91720de12c2371c5130dc50236021808c8f9b06940cf87cc8baf175c4cb81a50f99268e4f3896f13c227bc7be89b4933b1dcc231836512c5265e39985d70f51257e4aa8923079a24d24adc9191faa1fea4a5c7830f0e15cc3c445cf8b9e1ba2486cc0716da2d82465c8cb1219244621a8e629197232c5d583b51a51232e1db83b117592086461823f10291f3e672840487c30f8484987cf1651023600b8085011a057a39dc9a11b8622aa2e1c73b184e265a1aac5c306a902462a080909037178c76f4587811e161a3f7c013003e304c1ef473b934e2f0c4d1472f934a15cc4d44695a1be09b2308c6110d2a264a362c8c313d6242c4f78fef13c11a561af836312dd18461b0836312bd075e0eb91308baf06840cf89048ba315043c345cf8eda068c39945078a0e20822a3c5e3139d141e2a985510ee9012e025872489ab361425042f3811a0a82162c9150e5d083674183e313e108162a0881883f327ec74189ea809f013c247808083af27dc2a3854d13c5013e02784870101013e02782e281bb27fc4be89a9128a27ba027c081009e0bcc26c404f810241b40f781ff0d8a037402781d703f20c4c18580f11d62080410284bf041a017c8988e25200d0816040906d03de07fc36280dd009e075c1858eb1057608042e6820500be44c471f86cf058a3b2c7129007095e133430042c59c4a1842102c08120da07bc0ff86c501ba013c0eb81f906260c2c0788eb104020812106c30b0102081620d820d09aa389489a873b040908362eb85a70b9e174440d88cb1cd627ca0ebc3a51ab6085429e850703ae1612027c2f320da0aec16c8219066a17943628fdf02f208340ce821505b608040f785cd08ea40846e9850b150e1a54758906d04021b1407881f90fde017c898804f05891fbe2c087ef1c4a34bc13c8d108fdf175c2e78f1d0ba2206c4df89f313c63ed44ce473b9f7a39b2362c5cd20da080417982bb0d8a2a1416e821512ca086416d821d03f21cec6e78e0715411cee4b285cd06761b2e2f28aa08d8b12040404695866a1a542f28eca8d2b132c5e883330d1f05dc2024205840a25e22b6c5711ded013e274898b12ce273402789d087b30f6441244d592f627ac4fa8d0113490f663f1895b1d8a25f217ac36513490b9e48483d90d890b164e38d6b13b10afe5d38265994e048c6364205934227c402789e683e7103473441bd8b861fba040c08120da0b8c10e880d21fd02062e682f3010241b417381bd036e131430586871c360c4c0f985e712221a8c72341f39c360c4c34382e301ba41b42e68fe309aa307c132856c837b0204179907f01c63ac425041278d8634845d48d1b0f8e3492066c2c503e60814756408185e606f42de82bf03f20bcc0de85bd057e080417980cd0c1606f42de82bf05821b2c09381bd05e6033424480810bc625b42dc8413116a14dc1ce41bda0e60bcc15380cd05ea06f416e8dc10b9a085423f8c88837b182c19a833b037a370416b8fe085eb0334179847f09160a9c8368a8504320b72066c2f30fda0332040c5bd05820afc02285e503f2020414d8e072185049e3298a211c0e086409340cd85e63a345eb82e30e7603343048fdd0d5a071a066c68f054e0b9c171906d0e760bcc2e690eb03de03345508965101a086459e810f1a6a) (ReplayFast.packedGroup 6 0x9ac049806904da25d42b489e1102244fc4cd487f80a22244489481180a2244c186851b09922e1c3ebc19d0f1d1df64488289222e454a28dc7d700a23d5448942e38a360392028c81100a220642f788c90efa0b8c071887f054a06c415a80c70302052477689f080a320442f788c90efa0b8c071887f054a06c41488c7b20e20524028481185c61df4408830b05da06c419d829110321df417188c901c621fc1528e6b13e10b8e5a382e30de223221bcc2eb1c810b8e4fc89f313a20b8c79d89bc85c7031c17190c5133607141ab837912ea3d2c4f980c705c643144cd89d10efa13246eb4379818e0b8c862899b038a0d5c729838306f227841ce8ebb13e127ce06382e3218a11fc4cd477d809e21fc46482a50fae0ad44f980cb0ef92ee62c08cfe8efb12143be4b7b9772156a5a3c04f10fd08ee0278576834f18bc5a381a703ca08ec14582568c530d041f38e5d0c5201ba4f1c40b17cd19f6235905e87470e8c43c457b85f60a6414d867d1c36123c6b243d18af60f42268c4a509a125664f187e892573304685825517fd226e7098cba908b3efc3c447438e8617744ac4743908a12443a14845908a24ac44d494f83863032495c2a509063dec4954845809e211235ec6bd129d2b8e06581a11b110bf617e8b7292732b8c75046a192ba237c186889c840f1a8441741f5840e07d40104903929a015a04dc09b1b6d24064a7895d0af2255247fc939034a23623d2c187030602e43b746af823a1e9435781a112011cb639681a111fe240a070c04901c12db65b683b1076e2dea5ebc5730b461804252910c978716e485b40918ae202425dacc931ce52a260f48a88975b182c5a4c5c916910aee379823f0e4109a67ff8e5b03ee0aec1344bab876a15523dbc0271ad9040e6e6865b0f6e040a5b6ccab076a2de2542c187150a06125b5c00f1f912da67fe8c3e9693159c6a44b419da61dbc0998ff0967b215c73a4b298bde1a340c281890e692bae86486f295bf17bc19d4ab39a2609fc67e4a9d8f2e1d6c2ba870289bf086413744538bf62922208c45320b611f420884de8a370df4328851a906f20dc2b49058939f273c19b415b8d3e0084087815b10d90c9e193879a906f15a428281f50a411e6e70b8e36845b07f41bd85691e5220dc82c807d0cea3d44010406183fa0dec2b48291153a2ef44cb822d0f36018254ecb3919d52a4650089c716d235aa543c4630ab62682542c189014d21f611c8f4890db0abc43e406180c221b2541ca830de500662fe830b1cde0062541c74d01f21eec04391470dd129264ff8f471fa227e2436c999004120de007801d0232115443688268e0320dc0d2870094433edc39e40c18bc217b47558f230bca14042e382151db203041a2887a9057132c415437586ea0e1c34f49e98aea27a24fac7dd01a226824f9c99b01a21f5a4f1c80701a21e324e7cadf066926fe0f48fa8934f3aec52485588f9f1f3c21b43138626046c16f4205840a208a4d1cf5f108d267610a804f0b0e396c3b78232932f0abc64a46778236063c33b496590ae11324adc80f0de606843c6493785be2a744d34587855e02dc6a343a3910e150443f411180ca085487b81110536305c1d1863f18e90a862c382a0924b077c34a491595063f1a451c4cb03090d561d483548f370ab43cd487d88aa4492436c31520de0254891484f84da2ce411646178722341c30b47a780fe132c72287a7030507b60f681fb1cca213a433cba705d22ff240bc587224d203605280668f9b305c19c47a78172417a3c7c6f11f561a6a0a5c14b09551dae0f482568e9f086429c42c185824162368c2150a151b3e14d8e928d970bec1488e908d8b08547e542698b8e3e2a062c44d0189099e13482668d67013c575468b852e1a2a357c31712291aae0b0874e89270ab43b540ff830e02e46fd40e98982112c24980ff01d21182086c10d0ce9018e35c80628d2f0f1477142c1807e0b02328c5bf10da42922c6c60b102d151e2bc8e78895b182c17686aa86ef0e241bb831888c303fc0e243bd9e32092a17cc0430d690bce1488dbe8147028c13940ff90ae03fa174ca910ca10b96098847c8583092c34a40158b82140c28280148553181c2a3420d80ea31a2100ca8703f107fe3b183cd0e9907e60ea8cde83df031c006cd7f0019049e4e687d10346242a05ec0ab0871013e05e82a7009e0b9410a900c81ef0d8c5da40f39e9a3bf2046c54f1f61005e00b808d1f0d03860219058817b038417c8d8501e602f45eb804f21060ba487884cb1dba038c15384530026120c2e6848d01ba03dc57a82f30bda179410c8ecb19e210140ba8d9b0b02049c2c080c71d36170c1f08d0508be118c2c684451fa503de45185e50bc103ce0708491214603cc0f780e1210617340ff80f70d962bd20f7c48301c103ce25680e1817a038407980e303de07e421384a083f310ac05e41ef81c2428c0f781e321d62f5c05e85dd009e08041de820d07ae40742668e2512b607e480781d6841b38944ad81f903ae26fc2304201809e177485181e317ae43ac4ad82a903f307e41068200855343ac73342019186205485e89e681e73114070c04f17ae0b94153820101c243ac85182c101e624dc3678da9062903ce15382e5058207fc05e8563009e17343d38a85132e179416d8dfd1a65038610090f12146))))) (q (q (q (ReplayFast.packedGroup 6 0x5e466a81c703e7187432d8d60838f000c02b41798812135421f40fd815605f40f9404b815605f45c1801519a627440018179038e0204025849101f9012e02586dc838f05e407e807b092203e20bec13b1e1d05e60ce80fd01562b441b48c81038e05f40bc861d0cb20e646b28437087e38ec66c840919ae33541f28c00873327245f14179802a334c5ec81791705071e00a8cd317b22e0c01581610006071a1b4c01519a62f645c1802b02c2000c0ba81c797d6071c037862d06971884134ca7719b5071e05583e507ce3e4c5028cd681fb0054669807b000612840e3813b025232445c18c57005603f403d84a1027607ce5c1801513c103f602b80b78c3a37340844015932e01ec05580d9016e0e2c00a8491086e039407e401580f602ac06c80b70d320d2c1c58997159e2b447e7905f094209a400a843681b304ec1e340b7816e33540018b8307fa0fc45f58cd701771d440f940b7808e01ec5678ad115360d141c683e50732320406c80fd003602ec05b8c5706d214046014369868a000c71c841515d2335c66c8a69094a18dc33383d304963a5a07ec04f01f9036603d804715362b3c568836901b214647ff40d981560364787823286d301ec023836915350e6603d8047153602e41b4c345071a159c3ec866e82e305c4865877682e3150c2e8407b800602ac03d846b02e21204585901519b237545ec8e99090a1ce20eecb9119a905c603d80ab080e120421c410584aa0ba203dc07b07ca116c0018ad117b211ac5c18cd3005604140b88cd51d32077432a862700ad05c61df84090d5a30fa082ccd317b22e0c0828c9080f70f9403d813702e107ce1a18ef5212d01ee1f2807b02e3324422d8bd908d62e0c669810593a200ac00180570c3a187c6e6864f03ba0da466a800708ee041462b407b8902131c23590ff0bda2b3c568807b18fa30fa03dc4070d1e35e2001c00317d601ec5c18171075e0efc1e18cd50732334a0b8c07b1706155464880ab023a13d40b881c10316315c0908c1b031a070c0018beb159e2b447c9913901020f942b18bcb1a56321466581f315462d541288cb71c26331a0f9c555192202ac08e84f502e207040e1807b1706062c62b81211836020407c846b19a618b4310817999de336a0b8c1610aaa324427a800317d601ec5c18025023a2b3c568839b02e205e464084f719a631f431483af077e43ec66d823519aa187430f833f0cb618ac726806f19ba0f940f9462980062fac03d8b83004a02ac6b2843f19b2101c31444f7809e13d41e1846b12d236c40e384d50ace2f845b4439b8aaa324427a807b17062b3c5688c1b0242315c5e3839b078613dc51c8c3f07f2158c6fa44f780f62e0c0018beb004a10242038cd519ae1d443d9439b8aaa324403d8b831836048462b818b00062fac08e80ab19a602fc1d783bf21f6336c11a8cd50c3a26dc19f865b1c6a0e6a05fc4f50cc2361427b8437017e228a03dc0030aaa324408e80ab103a0f245ec84f51ade398c007807b09ee198653d84a089ef13d46c28d65087e44e421b84070996061480e815e80f713d40e081c31f2644e47868c208007155464884f7000601ec3308d6f1705198600184010aaa324427b8177183605ec5678ad10242315c5e38329190a19e466840038d92155464884f702ee306c05586611706009c8768cd5000610e4203840d19ae337466d85271ad9000e2aa8c9109ee05dc60d8661170643b466a83c319a60cfc66d83af0242315c0b98c810316009c0588e5500061b5471a46c98aaa19ee27a8c9089ef1554648811d01561b243308b830aaa324408e8ad1031a062c6688c570242306c27b867984f2332a330c11d0cf1197623f80f88caf02dc33e455593e62e0c2aa8c57023e2f6460d455599b6047432e819113e62e0c055805f08ee0f1c66a8cd3076235841e486611cc63f8432b8cb7136e143c71a85548cbb27cc5c1811d0ede0f2460d80ab078e06747318ed3009e05fc66d8cb719a6143c019847719aa0cfc1d88d610cf619721e3c3c7007a31241138fe08edf02dc08e89f3170600e4055804f0ede120403349f3833a014c674847713e527e602780f893e7014c0ce8cd5024a306c67480b7023a013c33e8cd31d3227c60158d631ac118a63148cd687330cfc87483988c8f05a432388d093c3334c4e8c3b719b5269e5c18cd50ea30ed466d40ab815641aa00ac01519751b7e3a881a30dbd266e5338a650bed244e27e89a6919315047c0482b8b9220aa433c5811a4d214e15b81848e63013c429472d98b20392357c2151d8e11dc2c2853c8807454c6e28ea087b7266443d83da821b2f0c0fe876718762d240868af509410e1e3968730858b1abc162410d8ad207f485385c9178617dc20182710472232425e8b4913a20e1c85b85f9183a0f94126810d0922244a086c11d00be0bbc086822110cd244e02781fd0ece3ca48538357216e13e42fc80511c4a266c4898a8693a30a4446449bd861a2f5a4cdca9113b1244e7a4891292eb0484174491393ea15da464c5f7080609ca43fc69f05b117e603f856903fa3c6482c43cf83460c7c1e78c3889cf17e4273405180a2232240cc3cd0b45204626287d78fae0c723a9cdf303c60c6c58e82890472423228dcc970ea63912028c9f9168e37cc0288913061a2c740f1887f051208e412788190a36) (q (ReplayFast.packedGroup 6 0x2622005c00b001100560c690b28017002c75888e48017261c0048e591ef10026781898a8007000c1df804a8007015c5c1800919a6274400a8c1b00ae2e0c013804b00062a540bc40098096002c648800919ae005460d80ab159e2b44204805b18ae00dc5f5847321da33641f2817902fa18dc640864301f900de1fe8043006d016e025840900163244055864080af012c0058c91002a0f0427a8141145a43b413482088097002c64880150156012c02b805b025620741e48683017d016e66a8b830ea2005460d80270012335c66a800300b5015e0058c9109ea002c648804b031602ac09681c08097015c02580151836315c0048cd719aa002c648807b1722020c31b86670c563bec25180b119b21294640814f02c202ea0a7c00b192206241d78159001e3942058ccd50012335c1a18c5700f60e7c2928bdb016102ee0b98b5317d502c666a800919ae0d0c62b807b034e0e7a041cc57002a306c0018a6e80f7005460d800300f5015e62b8cd50012335c00a8c1b0006269c03d8b908097005460d8c570012335c66a80030096334c1f38beb00ae3a646b0807b8cbe35d4537405780162314648404b99aa002c648805717d6012c0048cd7000602ea02bc3e5001632445678ad115ae05ec51683c309ea31f421b404b945a2e0a01bc409006e2c2c21d8e23010500de2008bc91c61002e00a8c1b0096334c019800919ae000c0058c57006e2e0c23b8cd51d32016a01bc3c90016315c01b84cd0012005460d8057016232046d5901d1905015e0058c5700ae332c0258cd30012335c00a8c1b00f633741438cd1032e19ac66a868317d60f9c66d8b451b2e2c1a03dc00919ae00dc00a8c1b136e18ec0c884e11902058c2684057815609e413d8cd11aae3372005c00919ae012c6698341002a306c0198003015e234458980571706002c5f5807b199609d4663822f04c2384a03dc1c9044e32dc0e68cc704be091202bcd750c46059a025c0151836012c62b88d11aea188c02b912f1705015e03d804b8096443c5c18cdb076a11dc66a404b809632040a7819100ae443c5c140578012335c00a8c1b000602ac01380570c3a196c04b840903b9053e00a8c1b0006315c03d86bf170501ee1e1800919ae02ac01e881d029e2fac56b83fd090a22bc2488bef00e3039421b404b806e002466b8015183612945458ac91706191440e891f025e01ea01bc03719b211cc66a804b19a60ec466d404b99b2102c02584eb015610e401b800919ae11cc66a83fd17d601c412183c680e31d445c1403799b211cc66a800919ae005401b8c1a809711cc66a800919ae005460d83af006f11d45c882a918ad002611e800917d607cc6488015183605a420381c719a600cc001803707ca01c45c18e99009508f60f98c9100122fac00a8c1b080e000c05583bf08ee05e462b86370c8e18ac270823d087100261fa8008855335dc468400983e632440558acf080e00dc1a683bf12e643640048b0a83e7005460d81c719a600cc0558acf15a207cc5f5840707ea13d48768a35087a33541d783c919b60d2c66e82a9160d0d2e1fa84070b32165c8338d3d07b90aa65c1800321ad07ce0e3801503e6050420384f5079230fc51a8269988613520f9c069038e334c0018b8303e605e46ba862304d107ce5c181c719a600540018cd51d3207cc481400980120aa2121c12f029d05e600a8c1b000611dc0bc41c78786103c20383f1006e28d464841a79c6a336a0bec0151836000c0558a6f0c6e2e943158b451921053e62b800b802a306c0578169005a000c4688637123e35d431586310c962d1406a80d307ca0f9c22d8cd3007a0f141c6833d034e002a038c3c9002a306c05583f5047a2fac316862f02d218cc48f864d038e10fc0a780711901053e00a8c1b02d2071c1e480030d4e116c5348c57025e135203dc8d118ad01c600a8c1b000602ac5378c570322281201bc40701562b3c568814f00f62e0c1e4843b087205f45f58037010a01c42cf407b829e335400a8c1b00a6059c30e86230cb6193403d816102d22fac56b8cd31d32358203dc407000602ac1218cd3038e10f466d8b0719ba166c6658a0514e601ea0e3c003038d090e203800301560f0c21c81c789c206a20b3c015225e306a0a7c19d002a306c0018c810162058c0b38b83004e090c32586490c42190c02b814f038e3a62121c19d19aa059c5c180151836009c6408163080e000c05581a909c210e41d783c300ae07cc66941679902101c00a80ab079210e4277816717d600dc0c08082847b005460d83e507ea2d145f541c7894635520bec4e10cf6005460d8003015605a40d4864b140a247c0c8817882cf005460d802d09c2000c058816709ea32448738b930c920934321814f0faa128c11e8d530486331a0bcca6f18ad03f62528ece81b3013c07a407b8326334200ac01500f6122c23f89f880f703f464880d9170601ec6698047002a13140b084e1000602ac5678ad108d60f0c279849507f605e41c581a919aa1434743864b0876336c02f8665081a38d45d5417987761024244870501ca10ea07ec4f50029036603d8cd30156036203dc01517b205842708003170613d464881a90696192a025caf3212d00560258cd3002a000c5ec83bf17063a7c66a404b8786005607e807b0096324409b801519a602ac0be8b830056) (ReplayFast.packedGroup 6 0x383c21e814b1cb21ba20a5c43d1cb20d2c707877709fa144474483570eb211843b1817b029510f61a58f571c1e1dd43c384fd0a223c044a0849904650d2e21e81e30096383c1a584411eae1e1c373804b054a2e74241875688b73d5c3a54441809610f40f18f670696383c220874d0e9215e46d0830d1d621c9a220c1e31ece110437284ff0ba615e46de8e810a622b1c65d83cb0dc20e5c26685bf16b111060f182a50ac2148c1ab83ef09d205a415a434b8db61c447ab871f0ac23d9c65d871b0a4613e42e985791d020d5c38a8b7506961c4a21ec04b1c1e37cc39086db173610562418712846708cc3a0440f863637cc14481e320ea09b2203c4cf0c0108ce2038eb10e8e013c0258407081e078c17884150b4a174c39f848915ea085424182330e6e26747698bbb16521b7220ac7470e4a10543a185730bfa0c3438744159cb2101a207c04f009637cc38744078bba1d121f0cbc30c49056615e8158838f2db40e3418983121a021ecc18d0ced0f5617786c487a712e41ea43cf8bba221a17cc1931cad037601d80dc85cb0b94250422d875e0f820f7c0cf1d6906ce0f183ce82cb00641cf40c18bde412c0b2401987a61d0c00c8af51d6217b406090091d56148c36181e31be607ba060c3d30906030457a85ed1e4a3ac4178835703663c8c12586c30b02330467f82f920b2010c11686b485f31d0c0f783d9047e093c44888dc83df222c79987ea8367078c6f98aab112903067588af50bda0bc424483d30e8624fc47080c112a206cc24d8de70e8d06ce44f82a51e4a24bc4ab8f49173a0ad46f9823f0f5e031c0f1880118a2148c17c9058803307bc2ee83d3113a0f743d6847f098a2274152895d056224b415a8019018e268c2b481b303021ffc440895480330a943a182b1056a37cc4d181e31e46014435e85d31fde006446f43dd854a11fc6ef41ef87a6177444e82a507ba1eb45ce82b5125a07bc21b43dd87a61d0c2ee895512ba2274152893d07ba17544918b51056a24d406385e31a5a0ddc0e243dd8e862554152895d056224b46f982b513460324067803105de045435b857300a216042e984ff1e9231bc2d781cd088e2c4a1ecc7f31fde1ff21e9ce5907a6078c6f9889f1c1e22721e9ce5901ca36542ee895d113a1eb47aa88de87472d6c1ab8f3705710e7e1d188d9073e3ac44a343a3874622644a4830d062e0c7470788ff128e124439e43a3873e12244a3439f9c1e25221cdc2eb1b650e3678c824b1a750da678b8871069b3ac42bb836910de21cc2b983a310d20e344258fa110820d342a6848d10e10e361c6836910de0f4c435839b1e5221a42a688710a9e3eea1c6c87306d221bc2bb85730b220da44378573073615ac1e9886b05123ca4814886886d30da41c68841073615941cf83d90bf219a4434885d09063e6400443d989060e7c00488350f260e6c2b2849100961b640e180f90f72295c5f184bd088221721cfc38d1082212c1cf848300120d7c23187b922510e7e1cd85650cd20e7c7b0838d90e612341c643d387a6017c4388e5910de15247dd43d387b20f4c354857687b33b0c43843d39cb221ba1cdc5dd10e212342bb839b10de0e8c43488730ae61f9c7ec88408747177443883a3078f0bc406043a38bba21c41cd886f0aee21ac2b882f1091a160442085491a4d0e7e24180088737177472c887087331584171438d9c1e21c21b4c5dd10e10d367d0884109023e5c004434b8bf613347158558855724744ec8d370fc10aa633081c284bf13d45b442438bba22fc246824304be22fc0278d431051097e02788290486097c00484911f521c5a121c243112e078c15588bd0552154c2a488bf11722c0479142ab83c6090c7b388b91cb2379445f42a983c622f415488b9048617747918b01117d0aa635488ba84d3131c797425f8906177445f4243916e090c45f8cc9112d090e44b88b71cb222f42a784831f62002211ec1df04e108be6468b2315dd082651b81ff96660ecc59741f78de61fa4067880683e7017c86341dd80be01420e3ccb3195e0ecc5be404b8e12120c3848eb10912012a0e0c5730aed069e2ab857683232074731852282fb1fa4403895916b5059e244848701ca11fc24585dd009e059c07c87bb11ee181c2778e8682f707fc3c14179809e211a0bad0490a39059e243842b0ac217240b381750a3a3d942dc85c1007a125c67141758ac208a410e81670b9204bc6f0849482cf121c488881d1ec9058e2bb85791111056602280f4829f3d9440e823682571d3448386e882531fc4412830d0ff503f60948656817f19fc2d040bb890a2592058c573122502ae15581f707b1022e3dd8a6a81073b4c3d2407b8b92275a02dc30b1f21015e01f80b902ea03d2025c6f50dfe13a40d2804b091a1c22025c1a50df6128437b84e300961bf4267870a80971b640d2804b0df2138c266831700ae1c042bb8b6f1cb21c1a02bcfe907b5012e1af86710fbe138c77c8443079613347f986fc806f132c03f88530125009e00f80130415002e43a83a28013009c004800b100a39644c4803715ea3ca44c685ed1306367c4c34037801239644c482f1004e26144c6857510cd009e4c6803711ca009c18688a6806f3ac40044027809e2144004802705e20c6c2fe82890b4e174c159898503c641da013c009001620142b7808b10b6))) (q (q (ReplayFast.packedGroup 6 0x29c08c84490b96018c263911105260362031c0630581029e23f80ef08ea08f405382a6855b09cc76b8436854f3fdc153843685570a9c1ce40a7814611fc5e984c9023611242e5827104e636ac09a81830fda0cac053423d81de132408d811904c600e422485cb0bc61de479084af093e34d4764823c8527131c5d7426380722f0c5a68eeb0a0a11fc1318e29049634ec21b42639dd611fc2b481fd04c6120c77f852284c73bac2b48e2d0ad207f423f84850146098c14a8767086d098e0fe8236835712541b4407d805e03d2039c50b03f2018e00889248073170403187ab090612042428073007213240d580ef055a0abc010807d04c611fc8858ea1052601d41378565086d0aa61ce822c852701cc01c84c9035603bc15682af004201f4131910b1d42018c23f85c100ce0b9c154823505aa0a4a154c039099201f4039806308fe06ac07782ad055e0084173826322163a842e082c9052710e404a83a70821098e112821904c60a4c0c182e705f236ac16f407d835600e4077807d054f159414a80a31dc501f601c85cb0b7a11247c28184807306ac153806308fe0abc15680f5146601f401f80390bba118456684990aaa0a2414882ab1c6606d20d5c06308fe0ab422490a5090a310c23685f50176321c1408436817741647698ee3052a10da031c1ab055a0abc010836f090a16f41bb82a712d20abc05d847f03560ab4010836f06e61ae42e082a909762f3c03182d180ea4052154c1ab055a0abc010834500e611242c88f0515ae02ea0dac90b139a379c78940bb88fe06ac23580bb089a1a7a05dc46709021214241807308d6061c15680bb036a099c140c2950b5d099e2408436836b078c03982a7054617b41bc85dd027613a42c340bb817641620d5c2ad08fe01241bf804301c202ee56683fa80e706ac15680bb00fa120c242848108fe159407089c5007e01cc03c82a922161a2a0d5c2ad017601f4240818480fb11242b5807d0286011482c418588fe10da05dc47f0175055e1ce8fd68297177471240bb8176052c0ab8565090a16f46af8f8c82af052c2de80bb18b632720a5c5bd0176357c175814b18b6442c1938db282970bac15682af004202ec15385bd089217d4242814b0d12055c07a8d7905a60d3c1ec847b1ad1052e14882ad0bea12140da84810b7a02ec0d582eb055e00842e084490b960cd459b82d105ce025c83283a7082211ac1338184817711fc34f85ef0bda0a9c2de85cb0296321414080bb22161e6a140c5bd0bde17b42e5814b065232143048483090a0a0424081b509be414c29882df16723cc41ce8ab28a630b547f044df8b9617bc2f685bd0296321422481770ba1052e24282810bda070c0a5859f02ee14c408d818d2216137c16f459f8bde12140e182810bda1124226834f0b3e0f642ef8531814e14c20a5c5ef055a12140e185ed0b7a11242e5814a850317bc2f682af055a16f422485cb065e008424285cf0386052e82c8f850502052c1a7859e8b9f0cbc2f785ed0b7a11242e584850386173c226834f0b3e08942ef85d1826a09ba2e7c32f090a070c0bb85ed044a16be6e2826e8b3f3fe47f28f448b230abc5e68fe502bd028e76980a300cd0b4e08d82d30592273a2c3c2b306d1155e2248e45119a40ac6ec4555926a08cc423889d127a2b8c3d64519805e0074007801b0b9214640ad45539be6012a2a6c6eb1c1e04ee2eb85ce805f00bc23589f8826f0bac2c340db8a0e08ca017c01b003a036c2478d7b16d604dc017811d017204641778c5318fe04ec5bf8a3d004a2b5c5f44137855e003c00d854305de3dac10e87ec805f0bbc08c801b003a036c08e80b9015a123c09b813b1af60f942a68b6716ee2dc408386370c5600bc56b8b4e8a9b0f9405c8119015a00a456b80550c3a187c6e6862b020e312c623802f17bd150e2e483750a32043a298d10b04dd14766f988aa84270e041b8869f0b920e9428082131c2913de0d5833889df297c53085f689ab08e46f8439187160e440218bd489a3012c37880aa87f70fec21b449b8a8215143a1449984d62ce41184497809e0f3a24ac6f10485118e63b8bb7024632c20e2c44b038a0fdc25a41f38ffe151440a417182e2013c00580cf03e612041ce417182e21dec3b8845b8a9a0142220cc4d16f20484608443d8dbe1ca21a5cdf3048504461768110837f013c4174189809e21520b9c96f136a279c7be89ee816f048c05b8054829706240b981be815702ac38c84150296396438f414b882a12342418233011a1c4a055c441087a105428080ab0e3e3ac485b870d1a821bb2055c0ab0e22118c1218723087a1c741a5804f029502ae2208501082a10f46ac85671e5a1c4c791835703c602ac22d871f0c06361411488b508ba3c6c2d682b30095116e05585f908b61bb2055c441082a35643898463048610f42e386db01563a3469b870c8157159c79185011e5a0d5c4cc822916ea22d40258c2b0156300a220c71b092a110438f44958e46105424688390465118e244841488b710f420a8d411d621c3221ec415087a1c6438e84410e3e0f1c246871b168608ca21ec41508821c7c2a7843c8883396420ac5dd0e410d2e70787210ac20d2c33487148697383c39083cd17ea10520a5ce0f0696052c39087190e2213f4780843d891a08ca0a5ce0f02961d3472c845a8297) (ReplayFast.packedGroup 6 0x3e403f9062814716e445a88c100be14e47128a28813702e433e40759cc20e7a039c2eb0d0d00ee2e584a0804f0474039807501462dcc14d907b0076026c2bf802681472074612402780760854013820b0d3e006c284831310fe0b7477480971b4e040443b914b0b89026e79f8217041501d6039829b21ed01ce14d8073046a3a9416b811d09b208dc5b98d850c12364c84885a1004e3dd405489e30cde265486740738792361408e805700e621dc7054073823a3b4c5b982471b0a0a6c0a7807300be07cc5f888210a8a227411f895480e7342413a8cfc80af1774028404382ca211a01cc7b111c6068c4b340159bde09ca009c481090a004c1318483007211242e58043002a015c03981f9040233c485282eb0136182487240738bca0bac1bc88770fd9015e00a80430026098c24180390892172c05a80c1044a015c10085e70bca01cc360839d07ee404202bc0b50026120c1318043002a089402b85e300e6017c02884030145015e00a85cb099200e424182630026010c0f68ecb1fee2d3422490a508fe10dc7c9856500ae017c02880a70145015e00a85cb099200e41318013090a02d402781ed1d962d3427c8cf10892429410d82250452078c03a840b132a0b3409a826100ae036406e88cb04f2053468687c71a1d04d60098039002a172c26481ed1d963fdc23f84370aca0a0203ac5cb002a132401c801303da3b2c7fb847f086e159421c807505010376289839e818302d4021801304c6120c01c84490b96030410085e70bca01cc112839d0b423d0c6cc40c1816a00542648485002600e422485cb08fe42947fe817703da08940608ecb06a624e43f740c19fee28e205ac0150026098c22484c90b9600e4242806303aa010c1008b4d1a6a3fdc85281f906a2120c5ec80b500be0e74028856501462424053d07d1d920a02051c1730a8a248c4ae89351efa255204dc2a902ad005602184850026098c24180390892172c00a809b169a07540fc82011a6a0d4423f80a7009e25dc4b2846d014602ee0528e62814702d41ce8295014502d65d38d1f1a461f1c68c40a7802a12142e584490072098c00980430906026c100847f169a07e41a881d51a6a13e4550815908da113411481c303c6089405186e3196a2df465787c71965028e2fa80c10739026e23f81c300c608a4503807300be04ea031c0dd0fd900560218485010211fc03185e505d60de41cd80150fd9018e242801304c600e422485cb169a08044bb806280e72c6411488b480c7004c224846d188617d42f780628087004c0fd8215089200e42e580430026075403984c70ad6026c08c899705c20c9405185cb00720464170856b098e265c192848508fe070c0098449044a357c0ea84830c1a15341258599014e42c464740a784ee0a1465040a3898e121401c80df0aad026e02180391a3901ce22480390b96010c727801304c60e3c04d846d181600e423f8215090a120c06f813702320b8418585dd00e5026e2648013190e004c22485cb0086075404d822504963a1204dc039008608544cb8d1c80c70de4148809b1b91010e0098485089217a4788804300c6007405187ed0436004c24280432102018a051c21d0dad018e22480a3014e11fc03140a78bc616e40478e630fda14ec16582cf02b9028e2f485b9089211fc2368063011e3c3c7c187ec80c7178c2dc8ad3143a2a5c4ca40438002178c009803907520eac4b68ad308ee274c3f682cb0a66283435d82611719004e24284810892018c0098043014611b42fa821505d62ef2051c043002608541758c4e8087004c13184830072018c23f84490b96029c2f385f50ad615945a68e4f08da13e41c783570086085420c8a850bba028c09d84e922a206d2053c0130b96112403180a708da17a42328c4308fe02ea053c467014e09cc7698ee2814f098c2e580a71da60fdc05a85f70fda1aec1658652816b004c1318043007211242e585e51c9e0ff41c740a78892004c23f85cb04e204d413885b9167218ec29c40a38bba14440da407382760c7427489048027004c0318c430ad611242e58073089a098c01c8b4d0a16077c1fe827080e7018c22480130286098c24182ab0145004e01c806304c611242e581850aca029c852846d0bd22d340398013026a1a52053c1850aca018c131848300722be405380a301c20aaa053c5cb13fa2d32051c4490bce17a445a846d007a028a031c0630ad615940c2406380c6004401f905880c7098c01c84490b96029c5a680b500c6076c3684063816a00e40538b4d0146098c031823d0a1633dc23f8ded046108f60318039014e2d3405a85090cdd03665ca827d1715018e031803905c2029c5a6902d0b96265423480d8816b00e40538b4d00c6172c1a8899508d202d481682e101b30c9483740b58b96029c01c8063169a0d444ca8ecb08d611fc02788571fee0b441568270814f018c051846b08fe282c50c8a03006a029c00f833d20b23834463866d016a18dc30981cb039a283459c8a10814f1fb42f18449014e03646b986530336246a06cc7ed0bc6112423e8ed112da194c6fb82cb0d762852053c7ed0bc6029c23e896d0ca60b2c50686bb04ee2852053c5e30b7211cc6b986530596289429f406388d6098c24180a700c6178c2f4847701b200445d782c081b316e405187ed116a0b3c29d82aa80c7)) (q (ReplayFast.packedGroup 6 0x1c68580bd0812349c1da8d20800f138406a83af017a102410f8ced076a33ca002c169225e187c3158b450c3218c417f802d0fb6001c06980d7000a02cc77e81eb01d60a2c18d40eb962a09fc12b400782d244bc07581350256187c3158b450c62193c30e82ff005a1f6c145831b0c6a050c13f876b04ae079400341438506035462f8131059e08cc1e18ce681ab319c1678cce800f035400380c906d5035606a835b0c1d04d60b482ff005a1f6c14580eb005a05a43ed831b026a05a417f824d005a1f6c18b8cb8827717740474135a25e187409a8dcd050609fc6628a6f059e318209ac28302d244bc30e8dcd05fe00b43ed8001049a35f409a824d03b104d614f8acb204504ae0b4802d0fb609ec09540eb82d20bfc01687db051603ac095c287063503ae126828b01d60c6c141827f0006076467a40eb85160c5c1268cb906360a0c13f800303b233fa074c1a50011037633780a5178902763f087dd0ae61f8a047c01f01b20274133808e81b302743a6801f0eda1e0c06c877709fa1e2406e876302f621142af8d4d0b4a12ac79583010829037606c8777011e0374399804f009612ec22584f11f4a1bca06cc08f0732004c37486f3013a1d343c180d909fe01447578c2481b302743c1856101ba1ccc304808f215e05ec7138558813b023c3c180dd0e661e2404e860901b21ddc74a805109fe15e41f082bb0ab50366027804b011e0374399809d01560a942b18609098e1e0c27e80d91aa23c9c78a86f303c60a5c8a940d98f06013c025808f01ba1ccc04e80ab054a1ba45a586f31be613c414b81e30ec613543c0409d8f0e252c2c780d9013a023a06cc94b0f0e023c3c180dd0e660e0c06c85f90ca2388415d8e131ab20bac5dc40d98f06023c027804b001a031c240823305722d0c0f18f5300a1027624080da811f013c09d80d90f060aec055804f0096023c1e587590ff2052404e84cb1ce61d8c25280e9033a12a2074c04f0096007c3c180d901560aec3b687f9011e0f2c0a4809d099639cc3b184a509c9036604e804f00fe132c04783cb18c61e9c0ce801f09d21db204ec08f0f0605ec25f809d082a023c1e5804f176a012a04ec2410155023e06c8239013a1e0c074878701d6307404740eb813a03a43c380d904721d643c1808f01ba1ccc3048c550bf21d8c3a686730e8a376c3de40e981b208e404e87831b5a3d240a6877681b30374399809d0eb203a40f180eb0eee0a443c0826b01b21d32075c0dd0e6633ac04e40e9813a03a406e8ceb0e6503a606e8733013a1ddc14887830eb2013c02589450e9a0ae475087ba813b1e0c15d8783009e1d6409a815915d6157c2d484ff00a231c479a408f9b5a1dda00fc04f026a03ac00f80e902f6050c379812b08fe1eec07c8a830116023c044809d07be00446148c19048a093c61141438026007c027813b8f76012c378841481d3007c07580dd0e66013c2f184b902761e1c0b380e915d613c476d84310f7603e41c5804d14c503a609d878702ce1ddc027801f01d61d343c1894501d21d6209dc7890972178c3c180dd0e66182c2b9813b1de6053c3bb413b9d6e007c075812b0de61d34374804f0096371c0b68759018e112c757911e803f03ac06e87330c1613140db801f0276315469686f302a6050c22583d3009e012c379878301ba1ccc05582a51cd60c2c3e64143809e012c3c18f9502923bb4055413b803e059c3c380eb026a1e0c0bd813b1d463cd4028413b81d605ec0ae874c803f11fc00f80c70eee03ac3a6875906ca04ec075804f045e007a09dcb810ec5007e3c180dd0e6606dc26280eb0e9a06040a4813b2212004c3ac801f1eb21d8a00fc0dd0e6603ac09a845115de0f4c59184870876007c821413b81ba1ccc26281b7030205243c1804f00961bcc776841481d704d406e8733009e012c09d80eb0de6050c0bb87768287037439981350276182c2e4882b0ace206c2dc87631c4214847b68758826b078c0ac40dd809e012c18b81b503aa04d40a180dd0f121df420a414382e61e1c0a1842b0e99050e3c181d50eee06d40a18763079a004c69c8758826b04d409dc04f09a2013c23f87ba826b0c5c09a813b04f20c7a0eac1b502e61e1c0b381d50e9a2e1461d84a083ab050c3b181730f0e059c3b681b50aca1e0c1e681d505c61d644228cbc83ab06d40b98c1d0f0d06d63c186f3009e012c05582a51cd60c343c44177a26e02aa0b9c783009e05cc0da81770de62bac1479047082906d60b987770b161e0c0a1817b129636ba0bbc04f009605dc06380ab1be6078c62880130f7505de02784d082e7013c0b9817709a217e406382690f7505de0b98783028605ec751814c82e71e0c0a186f3051e02ac15d904702e605ec7a4855d1d7201420b9c5670f06078c791837b00a208cc2b885491f0105761ab83e882b302ac027855282af031c01b414382861e220a7d15b1b5d0536794805082871054027804b02863d543744143861a050c25d804f0fae012a0a1c04f0096050c25f87d682871d64027804b054a2e7437441358e6604ec18e40dd8e9a1ddc3c182b101ba1d6467c8365128a1ba45ad81e315d6031c1f4913f02f601a425f8909150a061c39a849881bb1ddc3c1874d056213f40098aeb0a2a0d84240874481b301a489f40c1865e06b205ac84d0f3201ac3f440a79abe) (ReplayFast.packedGroup 6 0x17340f98393068e2c443db909909de198c6468627023a01720f9cb0d07e2077473e8b1083e317242e583bb153507b60f68a2316362c5c67783b70c3a003432d8b07077e2c3a0f6c091046a07b420681f103ea07cc2c141f5a1b2121c71d41f1882607c20f9c525162e288c5878b11005635b20f8c3570be617c420285c90b8e085458b8a4b16220f9c4b541ed812217242e382350a6a2c5c1df839c83bb2c341fe8a4a83a3014c0bc81fe831b00ac0148ac082f708240bcc17907fe28ba0bcc3b1076a28aa0b2c8d511a615cc467404382ca0edc0214165888228ac0928a62812302442d982150c7214e2048c5dd012205942e385811c4a2cfa0b2c5c70b9202441ce848f131e17342e485c7001605c45b1414d891e023a06cc0d90af215c44f6412b93ba15b44ef40d993d22792048c12b01222c9c205866b0b39024606c80910b8e08ac23b8b17161e000c29681dc82570364048822b0b6e40fa06cc0910b6e171c095829b0bba014406c814d15b628dc0b28095023629fc17081230d0a2aba0b2c2950cd62ccc2978cb9167d053614d812b0122171c2ee805101b2053450b81650cd616dc04a811b05c229b43428123153d059614a8cb915a9053614d85c70bba014414a852d0a52053423b8cb9166905362e385dd00a214a4296809105360a7414a85b705c205940a68cb91475059659a867f0b39053614d8295029a32e4540414d812216dc09585c70bba03641708123029a2ac40c6866a829b0a6c14a8cb8825702442db8f6a8123088410f8091091e00345118b17076e0ed45868d5d161d024610f82950442171c14d8a23162e017c028809108ee2c3c2938cb9163502462e38b1700be03642db82db14ea048c7fd8aa6808728243528a0e803312fc2b5807f07ae0db4202400d829a0064241800c8033013c006804301220e7c0958165069a24c40048019001a0bc410a800303a23be43b9820f06ce0d74064861a82cb013c0b2884902f224ba0b2c043001a05ec49384cf1d6205940c5417b82f2010c027883f02f607b20d3c30d099e129c79584070b4e069c18141ed809e0034758882e82f7133c0b2cf8902ca08ca095c00d02f604aa0dfc30d081d05ee00c8951008624cc49d800d1ad6069475888da8123013c00c8091108624a40bcc1651f5e08ca0b2c491001902461e3800c80870034178800d1d620034048801902ca010c4944165842a003457a85ef126e3964357843681230034027884906d23ac4027882f001a081c18e81a50255006600c81650122174c292800d05fa18143618c5c82cb05e40bd87430122059424d8f1e82f314940bd86c3009e02442e982070bf90246027884902ca255c00c8179001a3964048874280873ebc0954019801a010c72c8019037e14942c086c3001a39643a1850d062e013c178816510923eb402782071a2906fe021850d009e05943f24043873e00640068e590e86126c1464019808600343f98019073e013c4178e431cb2126a00cc019037d05ee72c800c82f32c04006414d89120032021ceb1001900de186878e801b17740bc814d0e86010c00681f312ba0e7c4aa895f1d4d003601b87ad097e00dc3d6800d11be227435087d680872274021895c80eb132c7108383040607c4732887a808700dc3d682b1001a237c186851b0ffe37cc0f48042806f2274152800d11be05343a18b9d125a00dc49e8e8f00261ffa01bc3dd113900360408847006e1eb40bd87ff001a24b403a850d03d900360bd87ff0102211c44e81f50102211c44e817b0ffe00dc3d6800d124601ac100895f07d508064aa8081108e2274152817b0ffe12ec22582b51dda031c896400d992e00320f6c081008505ee0408847006e1eb444e8c3d03d900de44e814d0e86020442380370ffe05ec4aa81fb854a0ad47768df3018e05240f1878500a23c8c79a85f50ace3e1a0bdc1f50ffd00de0408847054a05340bd82b51be6031c0f18037086d07e67948ceb10fa01420bdc081108e22740db860b12aa016c1bc87fe80b70a9402d8e6a829b05343ff804f02f6211a0a6c04f108e22740a681f5a26e0e7a0a6c04f029907ce28682b1008505ee4aa889d0aca37cc0f1829521c209b4028890102f507b6009892c83d727d415a41e586d22c7412141df9be6233a0edc8c303d220b2059cbf1016645145f940ff81fe060a0eacee70721038625f90628043140c78c856903ea00840708522836b38dc770824a8353139c2c7418b9e1605b60d4818b11d205b44758f2905e208544738003091a235c2a7816d11d609dc2ca41a98fea06a4473804f106207a46f9888c83533c2c0c583c711d1062e0b688eb031615d4477418b9b4a23b40b6852511d60bc443385491f4d05ee11c8fd082e7445c7b3416d91de39647844169891200220aec4c3178601ea0acc2131d55018e2de8063157d054e08c8c72829f013c42c81e30a3905362868042828f30140a3808e828706c476a41358fee3e3c404412b892208ca075c0131301035e2fa840e81ab2e744c040d381a6177406a40d381a61d94758848911fa379c4d840d58922272a069c5dd139502f605e825304aa2b8205ecab704a22ae2059cbf10f46094c65f402d83161b52003c795057a2bb2002c125000a0ebc09a812b02d244bc311864d0352138430f862b168a0f9417f802d0fb60a2c18d86350506)))) (q (q (q (ReplayFast.packedGroup 6 0x17cc2e485eb0b8e172c2f885cd025e3b4c23b8ebd073a2cfc5ec80a71336061c54e403b8066001c2d9804300760f2403682230a72037201dc03b0087001c0218065006602442f885eb0b4217242d985c7162e0e740818538808700cc04885f10bd6168400385f30b92171c58b8a7507922f6405380db09de047c5534033806600f61e4800680770514003403380660bbc01e85dd0066001c04885f30b8e172c2e682291da6020c3dd803b044603b4021403d8bba00cc00380910b8e172c2f885cd014204fc114813300ce3b4c008803d04e6010c0fb82450179010e2f8809104e617cc2e485eb0b8e266c52c8a5d14c609742878255102900ee00385cb0b9a04e407c4033800e0f2458b80430b8e00ec00680070be617242f585cb0be200cc58783b1161a2f64516812f17de13bc5538a7507ca1b340ee40338086171c01d809115ee001c2f985eb0be2105c0248b0d17b2050409780a509de2a9c53a8439006602bc46883e50c6e18ac5a28a4b07ea2c441a0861304ea07241258ae48093001c2e485cb21a1010e00383c90be217cc00380a5081a010c21d83e509c217ac0248b0d03ba207408e8bd9014e13bc17b8aa68093171c02185c9162e0e7400380a5001a02441d88b0f0a6a122c7f040438b92171c2e584310856003458b838b161a017c3084007808601240268007012217ac2f88433017d010e2db804314b60132021c0430122287c108824b04ea286a021c007009210cc026840b0b6e2f9c04b819918e601340c781950332001c02484270862133426e83c3008602a402f8a7f15322a3c55740a989c617242e385cb00122734079896680930124054800d024201242e585c90be20e2c0488a1f009a001c2f585a1085e19fc0984049809202a6239804c8093012400685c90b960e2c0e84049801a07441f2804d012217242e385cb0b9a012457f84eb07fa1284527811d05d2093412a8e71158501262f8800d076a013400380910bd610bc2d08b050cfe0122026c12d0b96172405481130b6a171c003838b08560b941a28ee707fa2a6c008809103aa3bfc12480bd009a2534250811d08ee0f9402a82e90c3a28fc12e8dcd14dd02a6089812d0172013400381050152172c2e485c7001a10ac2ee8610815304b4006804d000e044c05c8105076e02a45578113025a171c2e584a1027a00340268007017204141db85f30bd617c44cd80b9025a171c2e584a1023a044c2da82e508ee00340268007020a0edc897861d1b9a434a082c0a90b8e172c2da8aa9020a10ac17284a108ee047409e8a791e0e298a082c0a91552171c2e585b5020a0b942508b0b027a027c5318005149904160548aa9020a11dc53c8123084610d40488afd001a17cc2e485c70b6a2cbc13c8b1f012e064c2588a9309a62cac2528afb14c604f404785510ebd04160e8800c817304b40068113009a001c2e485c70b9616d40828a7d08ee0b9405c8b30820b2cec0488b03001a17242e583b5076e2cc459680a91d820d141c58aad14a23b9c1f28123020904b60268007012217c42f585a107860efc21983af0b3a355c0968afd13e22bfa096c12d009209e458f8d610c7a33ba096c2791641044e003812d022610cc0488af70bd617c42d08d5704f22c22089c12d009a001c2e485cb001a044c215838b161a0ecc23b8b0e822700342e485c70b9600ec23b8113161e0ecc5868a8d071504b62ce83bf001a013409683b7162d04b62ce83bf009a02442f985c90bd6172c2f88a7515ee2c34760834507163b9c5258d0707ca2af4277825512e904160828ac481730ecc215838b1659013605c80070b92171c2e5859d077e04b4215838b14561774026412d877e171c2e584a105de288a05cc091143e001c2f585c70b9617c405c8477025a128421985a11aae04c613c8a26825b001c2e485cb086210ac006838b024305e451b40b98262288a02cc5dd123900b62a0845a800f00b400380910b92171c02c80b90739040e2e485c7042a0e7205ec091017a291c520824f1489016600383bf00b2024411b81030b6a0b3c23e4103877e016401680070206133409085c70b6614dc02f8e2500a2114c2958b34824302442f8914c80b3001c02c4103891e13ac26681d30b8e00b42e485cd0836017c4c8808f0016263c4b584e31de20d944e6402d805a001c048854a814f171c2e584f5014e04b425040a98b8e172c05440b9842a08c2054c4f51ae1029e0548a3109ea10fc204859c80db171c2e584a109d6167202ec72f134101660488230809309e45924043831a28ac01a8a12805b2c9404882791609001e02e8007043616cc02481f10a76171c2ee80510b022b5456e400780ba001c016805f0b66171c10d853b00a2160456a402d877e010a003c043077e010c1d7805d0be617ac2f88a37165e2ccc015833f000e266c0538a7f0262086c56d8285167e171c01685dd155e049404740078b92172c2e6821b027a001c07c8adb0f2a09340b08059015a187c0e7862b15e201b41308a52814f2ccc090903302061872021c00d02f60174021821b15b6024413b8b048087102402e847705de003402e85f30b9216c42f585c70b96173428384a109ea010c3ca800701f2029c05c820d087501760f68a23161a012458b81f1161e0174292852719322c6a02ecb0d009207c458783b50be617242f585cb0be2) (ReplayFast.packedGroup 6 0x5240348df9096904d604788790026264c0678130825f182409741039186023c4e681350896205425f85e310f20a9400b8481194a279c735830b05d63b1c01981030272242460b413981660ccc6e78ecd0389045618b805b9216290c02d40f1848e2b9a02dc90b009e205443c89e700b6230a071c90b102a2efc18d804f10f200de8288df2802f25bc4f780370eee04d407884490902429409c8016806f20540718879054a37cc08a890b16c200dc18d411581c621e417786f1018e13840d8813f013204540a3413f9f8206c40a1843700ca051a09ec8c3027e273418b8141033a06943bb80e310f21bc4207813d018e3dfa0a0cb87118504fe18b8b60827b242c43c8149221a230a09cc44b09c613346ea83cb07d20d5c85280f1818e03c43788878826b264c0278faf10f104ce43c81318de2230a097c565022504b60278878824717744d240bf8ad6130c05f41219be61bc40f18156823f163c13d8594800f001c237411d800e056a089c0071035043e0038c02821b001c6dc4105800e3f8a081c0071b0503ee003810e81e7001c55a40ed800e204a075c0072135036e0038d4e81af001c19440d5800e402a069c00716b902fe0038ebe817b001c2fb40b9800e1712054c889054a2352053c57710f240f46d640a1972e326c0918c648123234c12188931ec61fc2036c56f1b463892024c4bd003d00ee4488037849e4002019c0071e221aca00bce1107161f242358016803f00cc758806d001a00dc01982f11b0a23e400f88f50a92013c419849109061cac0b680cf186a00ec87f825f01fa0afa01dc04f001a30d4646866f0459007e01b8033003e0f1c479401f806e00cc00f8e5911f1007e01b8033003e1224478401f80da0034270858b0a1a013c01b88330066007c1788491042a1cac2419081086e097c0b6899d0c2e0d8c0678c2c806f00cc72c804f009200ec01b885f10c600cc17883c710c216042b88d2700da0132024c037047500ee027803a807b060c82a826e807700dc01980d31cb2218c0e0803700663964431806d1f42003201bc049007600f40198037137e07a46f98483114901362a4800c807b00cc01e80911f7200dc01e804d003e004c01d80910012033c77882b90a1e0d940f187cb12c102466f38036809b00f418b804c806f00dc37781770075020e1868752806f034c01b819d170e02aa01bc01f01560c3406b8036807700cc2448083007600cc72c80911bce1d82048c9ad10120e344d540838076020c048801f0bf2162c036843681230c5c024804d826a13a44044049892200ca01dc03b00920134041c033092200cc241875f1f5e25fa026c04d001a01b62468032809b0a3c0698033009a152418d830d078e22b2026c28f01a60934019831705e234241e382a11a4e15cc4dc4049807626cc0698033078e26ec0268547138100f6244803280773964019c5dd007a26d402480830a1e078c01d806d138e159414a827300d200cc1f7896280db01b40698f57138501b6024806d007a26d40278865001a078c01d850f005a0f540478ef101d5020e01d803312c600f44da808306ca03aa041c03d010626d2036c06d007a26d44e3854f0066258c1b080839d76270a036c03312c600f44da836103c600ec2b282951e9609ca024c9c3007a26d401d803312c62514075404383d20e5201ec9c3007a07f42b4801f0066010c4e382e31dca444c14a86970d69010e01e8f2900a222cc0fc88fb1fde034a01ec01f009e219440588b3007a271c0fd89c2807b1584405801f1166010c0288501184a3d9c44d80e5138608fc0dc8a1102b100ce00f80d30066271c459803d136a17e439689c31016151c028403d800e00cc4e38563003e132c02486090bee00f4405807f052e372a024c8b301a623ec186801f007a202c28d8048807b00f44594033803e00cc4da85f90ace270c40588b3010601b479140838f0a0142036c1e3010500ce0698033101601b44594033809e219400f80910126078c019409181a608e47d189c28107013c6f9886480db37444e14049809e219200fc01f0916012202fc0f70019007e02f85dd0092122400f406786c6003202fc0830026019c048805f136a01b405080cb1782202a02fc06d0142032c5cf805f00ce02440248167138e01b447d819f0142032c041804f023a029c4b1816f00d201ac4058569138609c415a80d3047216ac85540a7898225941c1856707e627dc279810c8143013c0338865012303ec024408380ce013c7b7811d00da013c35580670bba2d8c4c0406d80ce012427087c30d8e176a033c4890093012472c808300ce22c402f88f90f82068c5c380d280cf019c02f806d0bba23ea036c05f009e019c44787a110660a945ce84830315019e041804f00ce34dc3c84067810634dc04887c30f3a034c03387b51f5e01b2033c30d0026019c3c540919c1e034a041c09101061d72048c04f06d21efc06581aa810712442ee89ae80db1244370406780be397c3d0405f9d6201262ee8048809b396445840498076013c43287c311660a9400980d4807700ec0288043901622cc0698547138500f6027913710c900ee01d89c7101622cc0278865007a44dc4da403d82e622ca01dc80b0b16013c432803b136a270c35b80510f0a22ca01dc1e9006737cc4594007806602442f585f10b4200f401d8033000e)) (q (ReplayFast.packedGroup 6 0x1c0b3883d034e0da200cc15d03a2007c00c81ac840720f47f7821080330f3c098801501b2206400c83011a950576098820302ba20f42fc848b00a204ec79e81ac8407080c1e78015042607e441e4213840604c41b48f3b003e2f0c18b860d1c11080e2fc80510262001c0b3883d06d22e240d6417784160054101801504161adc0bb420381b23f4402b41c785d63f04013813a837b0c2c7e28128822b0a940b9910d060a05e41858fc4807307440e281c1039e00e408a41919f4a005a052c0a5032106d60dc81a302f106661b0800c82ef3e7c00b4155838e003209fc1d103d20752040c149096d016e1598130800f001c0408d6702760bac0134007a03e001c2108588800f0a5c304856516e6407c2198421012e04fc02d84f71aae19fc1d281bd08fa0f242df800704363b8a09fc56508660a5c21381b481f7055400f40378732307200ac015002600da036c0cb090a04ea01bcc8b006e013c2bb820316c500de07d801582ee04fc00a819900da0c3418d804f006e15da07dc23b00da00540cc813f061a1d4c07d42119e52015a107c5dd21a901762ee805c802f177400b40918bba0242054c5dd0151029e2ee80a682cb17740b2414f8bba053a0edc5dd03b507ee2ee81fa83f317740fc40b58bba02d20a3c5dd028d02762ee809c8073177401c41638bba058a045c5dd011505f62ee817c82531774094420d8bba2922105c5dd207908162ee8204841317744ad42078bba3f6a101c5dd13e908062ee8bb283ff177486d41f78bba0bd20fac5dd0e7507ce2ee8cac83e317743dd41ed8bba20ea0f5c5dd2061077e2ee888283bb177444941d98bba24120eac5dd100507462ee884c839f177447141c98bba25ea0e2c5dd12cd07062ee87b0837717743f041b98bba1e320d6c5dd105906962ee88588333177448c418f8bba201a0c6c5dd104505ee2ee880e82f317743fd41778bba207a0b9c5dd104905b62ee89d882b7177449041578bba28020a6c5dd12f905162ee88d4828717744ed41418bba26a209fc5dd119d04f62ee88a0827317743f841358bba234a099c5dd115504c62ee8888825f17743d4412d8bba1e7a089c5dd0fc5023e2ee87e880db17744ff40518bba1e6200ac5dd002a2754243806c802b177400a801f011e1f74467805113fe004c0dd89a080db177446780810aee0a94047806d03d5023e2ee801500a227fc521812f13a900562ee806d002a013c0988576802b17744678051011e044c00a8080822701440908576811f1774028806d097e26844678979011e06c40278577022601a41f7913f06ae402400b4113992e061a047c5dd00da2684467808f223608ea036c01300a317740278577103e014400b81e903bd01462ee806d02ce27ec4ff811306162ec4028411380da3e4409640518d6e0142036c5dd025a013c2bb806d0c1203941cc85611342044c00f8e7f029901b62ee812d13fe27ec35b82eb00a22ec47778839061613345f2800d00da3fa45e886d2825b17740278577025a04c64fa86f1119d04b624285dd0fba233c0278577054a04b2097cbe509c504b62dd808e8257151400640fb8bba233c4fd8e5f063a207c0ce840f0bea1e3a046c08d001903de2ee8823103e15cc41240db8bba0a6c02e804f01b2389406d85010746177414d8e250ade140402780d905220a6406380d1019e027404781b10e9e3c8c79a85f50ace37a206dc5dd009e0a4414d80d900ba005c5b180cf011e036c247800c81b717740468fdb01ed03662ee888903820f3a036c5dd05d6036c8718c9f01b2421c028829b023601b42c089430742305a06dc0d905d6084410c82210fda036c28f837107021a7c07d40db8bba0a440ec804f05d60a6c06c90870b02389467f903d0b823da4240808f1f5e1cea06cc2eb053610dc2b38deb02320f6a03bc47f0706159c71c83a700ed034e7f4801e819b036409540c181aa0f6a00cc573079a3acc6a24015897e016c2b5807f01b6033400c80d3002a0302093c4b7003d040e14a869c81ff12bc00f40e386be003202dc05b0bce0a441368b391bb902f62f485e720b236ec0c1405b8bca016c113822906760cd481c82f3081a25c202dc7ed0bc6016c3298bd30522372a02dc5e90bc60c8c07f8321043609847008a14802f005c05e80e300b502f63e8812d017a264c0688130817b11fc00bc9cd01c6242c4f780bd002e452427140bd825a02f4097808e817b230c09682a5017a27bc8a484e3139902f605e87d1090a040a071c12d11860c5c4f7813301c6049c5c340e38266230c18b89ef027a038a099c31716c2230c40889ef1eaa1f42097c7d1019604c208ac9531871040e5ce8992817b12fc00b890b009e21e44618b610fad00f618687d6802f013c2f184bf022a005c05e803d13dd02f62b18609017900f601e81151042279c08182ed0362230c43c82a5102a27ac2b98e6b06160ccc2bd824719f633fc20982c6802f00f44e68017118500f6097804f007904be25f85e300fe036c2b581330102033400c812f065a00540d64133826a06c472280c7026504be46185e301b60cbc1988ea1047204bc0a480cd0ff221e2066c08100320332097c5e301b60cc4750823900fe15ac00a9153097e27bc09789eb0fa6115c25a83cb1c3a279a01ec87912de04d422888c3036212fc14882fb06663dd4185869b007a) (ReplayFast.packedGroup 6 0xc6c2078df3049e05ea0b7c2030992132c0a68141009e05b60988e7f0276123c0a080e31df105ae6a6801482b300540a58fd082a30764349816c828f3e941e7413f9f8204ea082c04f107903662478066812f069c00f8213042e025a062ceb102960bac2c08d27009e031400c80d9077a33aa06cc01702e200b411d40c58276052c2c0804f048e33fc24080bf84163ebc0fa409585d6015c02785811a4e10dc026800f0189021e0a4822080e712240398087012a013c05f80d881d70bac01340d98c16022c1858339033a05aa05fc48900e6013c051813b001e0bac01380bf0296160432e8c36817f013c00782b90de204e435b81da80e7025403940a38912182c1cd830b009e0064003800f0de20ad40a281650b4e17f2043c2eb012a021c2768332810f0254244813b004e021c05180bf215236fa051c4890276009c26680a2810f364404340a38616013c00780eb02ed021e04a8687091204ec01380a3020a19fc0278019010e02d406c8bfe820b122404a80a30616133400780eb8de22d7c0a240a38d0e013c007860b1b660ccc0ce80a30de204e409e8ec50259028e02880b502dd02860f1804f16b60d5c79a801706ca04fa04ac10508fe122404a813b05220a6c027800f0d6e03c400a8177002e1bc40f48133128a04f204ac10505220a6c244813b001e182c26186a3012a06bc23f8487028e087c11580a3175a03ac0e980db002e14e429e850908ee091423180a100ce07d20a3c29b02760cdc0e980db032e32a45ec8c36822f019c00b40f381b203dc0f480f2820b1224027829105360a24007814b02ee1bc42c9813481e3063c047911b0271031611d83ce813308b4690400f8912003a042c13101a2044a007c00f08fe013c24581f0801f031c6668a43098a06dc08b809f018a060407881050802121c2448099010a436484a800f03020bac0a3815f08e203fa078c1490bb2378c3298193123603c431f87c4822f031c0db84c503020654175868709ae305a079c01501ee411c0b240c58c1606dc14d8a5480db074406581c0808f04c406581128017120c23f800a8073097415c80b48017002c1e18437089208f400b8223009e0f3c263801303220632019c01709fa145473581da801700cc56b8481009e002c22482151e8600e40368373083e1a7c7b5881d008e14cc84580f310da046448b82e080db0854840838f1ece146443d4039842a0e1420c80c500d900ce0058033070a085401c8419018b11fc7e6406d8a7a166c20c403380160854224815909921204005803908121c14009848507e210ac1fe881d0a6600cc118863b164e14e489083590a12221408b8151018900e6005853d081a16642cb8e0518b500de35880148017120c02b847f06ae013c01b823d0016005c5448204806f013c01c84830262015c1ab803702b201b400b40378072120c02b8357006e005c0278250806f044c1ab8383006e0534754817284a304c4036c013151205ca01cc48308fe00e40368235070608f401b823506ae0954128825302f1095611a81cf04a7364c848425181ca015c2e98ea9025e1824848829b0ade3a2c5b285fc80db00e42418357078a0df40098057002e13ec016804f00da081c28a406d809e005c27d806d107a05e40f4851480db005c27d829b0a2a078c175823680730f0c0278317090611fc11a8383047a039401b8251038207440ea806d00710946241823508fe08f41c485611e4a113c02b85d3002a3d0c7be857903f217ec125c4cd01fd08f61be8fc2840b004c102423b8de204d211ac0570256005a0b5c08b0616067c41e801900a205ac05a816f08fe12b40f8416b8986122c23f8051034a07c422f877302d6110c0a4801e8117067c41e8235011610b420e848b1c9211fc0f880f909ea303a045c019011505de06c8176846b006411a808b816a074404780511d5229c423f81d1034a022c24e80e2846b067c41e819d085a10ac20e8e49046a0a2484f4235879e03642c9419f8032023c0cf83cf1cbe08bc098419f8262067c18e822f861a06b20cfc019045e059c00b8235016a0744028819f009612740cc83ee846b08bc11a83cf047601440cf848b009508ee00c8693011d08d6215822f845e06b2119c1a701fd08be028836903462e1c098400d87720032116c3b3001908a61da800c844f0ec40064225876e0032111c54f0019057e251815e803f12c400f42218966007a10dc4b5003d08661eb801e842f136c00f421389ba007a108c459003d080e25f801e83f312ec00f41a788a2007a03eceb103f1011e023807c829f39640a7415d9cb2039206ec3c101b9009e027802682b339641cc410d94860432070c48f0275020669b805080330054098857d01c20f3c003883d0032005c0988081003e06b400a830d0bfa36bc2d38601094a413a040c01501c20f3c003883d0032005c09881ad061a36bc2fe83cb0c02169c26680810609038600a8019002e162c06c8f9f048206b203dce2f1bfd006600c85e3035a04c40708167097201ec10183ce81c305740e88263034a00642f181ad0ad204c41b480e100a2447400681a7079e056402b83111761069e0038b8910790386131801902ba07441b480e1034a0da47ae901d091e0f2c3ef800c81c3138c27484cd033a40741e583e907d60d5c03480e1106d0066009801f035a04c40d284450032))) (q (q (ReplayFast.packedGroup 6 0xc41528ef908ba3e742238173022a18545c386451591016e021807100b604cc09c8b5b018e3be422e81930b5a3e7400b85610da6039202dc071015204ca021c03300e2013c021805b015205ac77882430276022c048405b809e029c03880431de204ec15280810106016c045c1e30206438407282351f36005a040c099014d010e04080a68067029c0278033034a010c0c78081814a04ca021c033009e06940b3801700e2010a019c0a700e2013c0408131035a0c34019842b03a100ce00c813102ce022c26680328103059c00b8071010202cc5ba86f11be6044c06380cf03c607a409d817322760adc6c540b3814e0204152889104ea4002040c0710166030c04081388187059c00b801509fa145477881e30276043424e90e08103059c04040b380e202a65ba812c814f0774027883d031601c4778813b014e005c6f981e303d205e408190e1046a3e6a053c04f107a01c40c58ef102762dd4097848f01c9025626680d28103010c00b4071809e020441e81dd00e2020404a81790316029c05481ce812b0204027883d06ae077404a8df2812f20f40c5812f187a0772040c357009e020409981a5014a025c0c740a58106050204bc13302de15840a785228103020404b80a5009e04c40d6848f027643f42188368814b019c0728016812f020404b8565014e0294054c35706ca444c00b40a78bf2109c08b40a5829a06fc09e4097809e020404b80a50152029c0b3834a814f005c1a580a7137e04ea054cdf3027102960278081012e0d5c0f18f65002e019c0f4848702f5025e1ab8faf0276025c09c8df303c63d9406c8016812f05ac1ab8091012b078c0f48f65002d02467d7813b05660a8c2d380a905de387c185902f1e56245c04b4081812a029406183570166013c040809101ae019c00b8f6503c6310406880c481af013c05980811f5e0382062c113025a0224152803a818702940b3801706ca019c02780a703e22d8c21381d08167013c1b4820f0929029e0b3849d022d029602781411b6a06947aa8132812b013c00c8095028204cc7aa8db4812b013c00c8565012a02640b6812d03660ae204cc04f00321bc402780190aca026204ac04f0032159404a86f1013306fc00d40958486059c00b843100cd024609c817902f605cc0da8b868083069c280804101da0dd410c8354811337cc0b682b8810b083c0d54077987a06ea03ac2411f3d01c60f686f080db21f402b406b8ad216fc10882c3069101462938c991751011e2e08539082e2aea00fc21b1ee2007a020c1a71cf500fe02780188073078c0f49143002d00be0718ea8803702140a04013899a0882008c23902b1002e241848500a200441c1837d0276002c07586b702960252008c0110276002c028804f0892006c17580eb007200fc23680f514662cf408c8137043a31cc3f68013029632a401780d6807f002c09d80eb08fe014401f9087018900fe26384368073002c09d80eb00a2148c017c47f00a2159c133401b80160bac24080510992057423f801100263cfc0a58d1b086e0104406807500ee02645d440138d6e1602008c4810026006c00a847f00a20e24008800b049200bc022803f030a131c2b38f53080a1f3c175805707960a640598dbd02e500be00d847f00a238a421b401b9eb60142005c0510026002c23f8485003603bc2a68f5b023d006e028800b08fe38a42408f5b086d002e0288481005e11fc714807100a21204242802f08fe38a40e1854d003610dc2b08a070016243c18c401b890a1204406400b80a200bc242847f0386120400d801d0232047401c8517014a04ec005890c80731214028804f003600bc00e811d0a02015c7148013002a21b40618119011211fc2a681c3089211b42fa85230276078c4e9803908822a94036804707ce36f2017c06b01be0244242802f08fe01440638481009e10dc09d8f6503c60ae40a8409180d6037c0178051090a04ec24080130ace24546ac83cb002a11fc00e80570cde2fb42668dbd0226363c0a1406b80a21204242804f01ea0394063847f0026121409d804f01220542028c04f0906029c00b84850276004c260805100d633840bd406b80a21324242813b098e01ac0e8806d178101462648013098e01440dc81c103d205c2035c06b028e0fba0b8c147072905460ca836881231bc4048411f89d205440bd40a78026112423f8483090a04ec0b8811f032e064402881310342363c6b584cd01fe0f2c053411f82e2120c23f811f032f005c1b491370485047e241811f002e05c422484850276071c7d28195826206b487e883c832703ec43641718906004c0b8811f08fe05ec242813b037a36040e3817882e3120c009847f02f6121410484e8828f12040cc411f828e005c2408223023d051e0098017089206340a38013031a13240fc84c70376072403583eb079a00520a3c04f028d05be89b801682b3056402b408b8032023c098816702de005c04584c5035a00540ef8fb507da0c1c1e580868067023c2ff85a7006600520b7c30b045e20f414d858c82db04b4068813282d713140b7816b09c6090a0b5c2030992013c0b8819302da080c262816f02e205ac18684e303b1064e0b884c902de080c099818b02820c340b54171899613140e2816f09c505ae2ff85a502d505be02784c5040605bc26785f504860764186836903ca) (ReplayFast.packedGroup 6 0xc7424682230351007e72c80068037057c22a8cc280333ac40034017802e1dd4095877a802f088c5104015809e070c1c380f91819004e3bf84cf0ed100460738006801f062c074843c800f002c027800f000e162c0bb803f001f004c007801b0272001c0998015052201f400b814500223e8c0f1823904d61e04034913f0279003e0078011803604cc0088b9b0259003e00d800f048604cc008812d003204f4879802f0342038200cc01b0562076c0f1824d06f6159c7918020801f004c05182b10026003c00d80070b160ad415c82a3028a04e40ed80730d6e3da4185801880370a9400d82b50022004c007820e80370044158801b03e21bc200dc027000e006c0c7858b003d009e00d80070022162c61e81b9003f37cc0f4848f004e005a00dc01305f6006c00f848f002e001c2c5808d044601742c7401f80c2004a00dc4e1000e162c00f401180260044521801b04860514016899f00f23cec2718203034e133407f80d30f7a01ea016c011003604cc0a280131486090c1488017005a04f4018813b05f606c456f84e3099a34e426783cb046500c600b801b026600b40f7813c805b004400982910805006e0088121222e00b4008801300360a4401882fb036201947ba884e8063005400b80070b1604ec88d805d00e900b600880070b16004c52184368037004c003807d0029004600880070b16006c013c6b70043001c2c58057029608340268f1e80370ac4003858b0022006c0f1837b002a008409d80f1017e07ec0ac8133019e0282010c01b03c6001c00982fb00ca08dc14480db0b25006e24780268023004400d8021004f04ec7d48df302650086003801707c6015c08880128037001c00b822318f1004600b81e90272001c0c7911b0276123c046400780260bac00d8011000e078c044401180260044013813e800f013c0098011000e082c00d8e13005a00840d2808f03c600cc00b825b0ac2309428080e5016a2b9c0ba83571df20102010c021005b015c008804f0026001c00a820b02c63f42010c04f0022006c0f19087002e109c0ff80368037004400980270276365400d80110026001c7e0804f002e06940c78db502662d2c00a401b8022004c013813b0d9e365400b80671f3641ec11a4011892e04d40918077026a004400d8121092d006e00d8017026a013c1e782071be5006e0088157026a17e402783cf0ace37cc0f18f2300ae006c00a401f891e10da008c1c9024600540088017128a007c0278206803f013c0e480150246004400b894503c607dc00983cf1de2028c09d86cb086d004600a8013003e33ac7948010803f055c00d86b700ad006e0c68c15047e04d200cc05702963682009c01b0032004c24b82010475004e00c8013009e025a009c01b0032007c01080130032013c0cf4013802a004c0188573005900c661e8144805b0c3c2fe85a71739004e00a8113025a02740e0830d221a26f42d18601029201241e58012803f007c010c1410266013c0c580191b6a3d540d2401f802a006400f85730042013c0d6816d16f609d42c940218032007c010812f187a0412010c0150ae60c3471e85a3103218042d383cb099a413c0a48126803f00540ad8113028a09640b98c3d007d006600d8031007200640a0814d028a056c00f8173002a0a3c2c9804f026203cc0fd8016803f05140278131223637cc09d81e300420a2400a801f002e15a4794806d04d900860a2804f02621bc40638df303c6446c09d815b02d60c7c0ce8187030201e40a480151eb203ec00f80170cea42d200fc50d1f2e075c1ea82228033013c00a8043007205ac00c81d1007a04f200cc021003e005c018857300760d944a2858f03c6088c01683d502763bc400c80f08043010c0b581a5026607ac3eb401f8062010c01d803902d600840e8813d03aa26f488681490ad201ac00f81e1043500862b9816b00420c342d185fd103218041e585a7099a021c8274021827207f40104043807600e40188179039e0774027883d1be6078c00a8573008600862b48573216a148c791802106ae403c7a08094808701d400b403b807600e40e7803102d6077400a8573047e352c2ad855d1c9616ac1e584cd010e0c2201dc0151eee00c201cc04f007600e4090801880730054027803b0062006c021823f02ee016402d815b007234fa02dc2150036016c27c84fd002e3cfc46080c080b700ec01885731ced016600a878500ad010e00a801b01ee00c401d817302f2013c04789bd025205ac0d385a30796092c300403b809e04cc0ee801b006205ac0d6803b027205940218059002e076c7c0809103e6121c12140598ace1404791899902ea21ec34f82151e7e2304087404382ca07740a280571192368400b830b1f02159c02b804d09261b4c0a9837a8077051401885f9002e00ec02b802d0aea0f8c0f18e9d22a500ee2fc8017035a04cc0a2801b006205ac01d809104860054058842503e500ee03f81ad03ba05ac0f1906922a6024c701828900fe314418f80c7033a02f470c821505c2040405c403380be0692018c01b02ae006c24b801b00b205ac01e81348037013c053801b0032023c09881ad0516224200dc033014e01c4027804300b600c404286f102fa006c5c480c48063029c02d804300e20a946f98031028200ec0c740319de204ec2478df301ca005c0f386f10192)) (q (ReplayFast.packedGroup 5 0x60078039000602ec00380010072003c005804f000a2d5c0068001000e003c0048ded19322e6413d8ba8801300040028b57000e003c01d843716ee0f94265800917420fc41fe801b169e1b345b340098002003c5d18227174d001601c800f0006078c020800b009e323472d804501aa046422a8827000a11f40cd80368007001c0008039001e013c0018009174600c45d385ef044e00ec21b805117422ddc00c83fd0d1a026c0c1400d953a205c5d440098072003c769800b009e00c42f78009168200f2004c0070072003c005804f01f200cc00a804d186a2a744334005801e0d443374003800210240028b7f001e11dc0008039009e2b6401083ad067a00145d08b6716ae00d4057810b0c6e184c0e581cd00062ce45c7400580720372000c01f0002003c337800b009e00e4646801d081211dc1cb80531bda00fc21b843f180a0f9464c809f009602ac1ed80171be6078c006802f009100060028007004a00ac0148023000200e4007800b009e10dc00483fd129a2fa4214854312d10026029800f00850016029800f000a08b4114800900260494021803b001e013c00883fd07e20fe413284750236046407e801b046630c4619909d1811006e0278475023603f4119801b02fd004e01d8ca68013003c002822d00a6010c0078005045a08a401d8039000e10dc02a861f0c5618746e6805718da11d41f2804f0096002c009806f02c22dd40044013801e10dc1fc83f104660ff432c8c9907ca00e45fd8bf917fe004c1a183d080af014c01c800f0016013c5378109020e055460680ad20bd0016002847518d600ec05b8ca2800b00145f6800f07b60042002c00f00ae00ec6518039001e002c027896907160ff4617800517ed00ee01c83d90075015e68b82251a3d01265ff892b05d100ce019804f0e0600646064015809e002c01c80148087346468b82291741006600c82c480830064031403f8032097a01ec0191651001e6c28006807700646ec40398922001a01bc019062900ce00c81c280631784003402f819a019c2e1402d8912001a010c3ad00163232007c48d000d002600380190042062c027800f0e620bc424480090346124400c80f90d22253a007c019000e1244244800f038600b41788019000e124424481c3001e013c07c8e59002a12346538c0d009a032c1e38188805b001c248802d05e20f1c2468ca7009a1d52016c0071cb2001c24887568043001c0108168804f0bc400340218032001c010818b034613842488019000e013c0e180f90eb644aa010c01f0032062c0d18021004d005600c8014804f00640c58b87115100563cb801480430064003818b0346) (ReplayFast.packedGroup 1 0x27005a000400382150006351c89080470b09000e0008215023600dc16f847905b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27087 : (runProg 6 (evenMask 217) (s27087,get4 s27087 0) p27087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s27087 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5257 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5872 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1966 104),Z7009,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z294 u69 69),(R Z5411 u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z6230,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7322 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z4022⟩,⟨⟨Z493,Z5633,Z493,Z493⟩,⟨Z1461,Z6508,Z1461,Z1461⟩,⟨(R u121 Z2535 121),Z7654,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4793⟩,⟨⟨(R Z701 u94 94),Z5766,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,Z6798,Z1754,Z1754⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5309 u117 117) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1002 84),Z5988,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2062 104),(R Z7105 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3353⟩,⟨⟨(R u71 Z365 71),(R Z5540 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u87 87),Z6300,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u108 Z2294 108),Z7443,(R u108 Z2294 108),(R u108 Z2294 108)⟩,(R Z4374 u93 93)⟩,⟨⟨Z548,(R Z5652 u127 127),Z548,Z548⟩,⟨Z1637,Z6574,Z1637,Z1637⟩,⟨Z2611,(R Z7753 u28 28),Z2611,Z2611⟩,(R Z4824 u93 93)⟩,⟨⟨Z771,(R Z5784 u117 117),Z771,Z771⟩,⟨(R u107 Z1796 107),(R Z6840 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R Z2926 u116 116),Z4983⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5356,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1038 23),Z6046,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u104 Z2082 104),(R Z7161 u116 116),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3441⟩,⟨⟨(R u65 Z428 65),(R (R Z5573 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),Z6370,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2386 126),(R Z7530 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z4566⟩,⟨⟨(R u108 Z590 108),Z5693,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u1 Z1666 1),(R Z6712 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2667,(R Z4845 u117 117)⟩,⟨⟨Z806,(R Z5832 u117 117),Z806,Z806⟩,⟨(R u104 Z1851 104),(R Z6881 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2962 121),Z5033⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5392,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,(R Z6132 u28 28),Z1108,Z1108⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7227,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3649⟩,⟨⟨Z476,(R Z5597 u127 127),Z476,Z476⟩,⟨(R (R u91 Z1393 91) u123 123),Z6450,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2454,Z7605,Z2454,Z2454⟩,Z4743⟩,⟨⟨Z652,Z5725,Z652,Z652⟩,⟨Z1724,(R Z6746 u116 116),Z1724,Z1724⟩,(R u126 Z2809 126),Z4880⟩,⟨⟨(R u65 Z856 65),Z5855,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6915 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z3119 u116 116) u123 123),Z5054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5285,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,Z5962,Z910,Z910⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7058 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z298 u69 69),(R Z5417 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,Z6244,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7370,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z4042⟩,⟨⟨(R (R (R (R Z518 u3 3) u15 15) u27 27) u43 43),(R Z5639 u117 117),(R (R (R (R Z518 u3 3) u15 15) u27 27) u43 43),(R (R (R (R Z518 u3 3) u15 15) u27 27) u43 43)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6534 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4797⟩,⟨⟨(R u71 Z733 71),Z5771,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6812,Z1758,Z1758⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5333 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5996,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2069 104),Z7122,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3372⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5548 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1270 121),Z6318,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7452 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4462⟩,⟨⟨(R u108 Z576 108),Z5667,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1642,Z6602,Z1642,Z1642⟩,⟨Z2620,Z7769,Z2620,Z2620⟩,Z4828⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5788 u127 127),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u107 Z1805 107),(R Z6847 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2945 57),Z4989⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5362 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6060,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7189,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3470⟩,⟨⟨Z450,(R Z5579 u93 93),Z450,Z450⟩,⟨(R u91 Z1370 91),Z6404,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2393 126),Z7572,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4650⟩,⟨⟨Z599,(R Z5697 u127 127),Z599,Z599⟩,⟨(R u65 Z1694 65),Z6716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2672,Z4854⟩,⟨⟨Z811,(R Z5836 u127 127),Z811,Z811⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6886,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u126 (R u121 Z2996 121) 126),Z5037⟩⟩,⟨⟨⟨Z247,Z5397,Z247,Z247⟩,⟨Z1121,Z6172,Z1121,Z1121⟩,⟨(R u108 Z2175 108),(R Z7249 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3752⟩,⟨⟨Z481,Z5612,Z481,Z481⟩,⟨(R u91 Z1424 91),Z6460,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),Z7612,(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,Z4749⟩,⟨⟨Z663,(R Z5737 u127 127),Z663,Z663⟩,⟨Z1734,Z6756,Z1734,Z1734⟩,(R u126 Z2816 126),Z4884⟩,⟨⟨Z882,(R (R Z5859 u117 117) u127 127),Z882,Z882⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6949 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3198 126),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5297 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5972,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u71 Z2018 71),Z7074,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318⟩,⟨⟨(R u71 Z327 71),(R (R Z5517 u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1219 84),Z6260,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7413 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z4082⟩,⟨⟨(R u91 Z525 91),Z5644,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u23 Z1568 23),(R Z6546 u28 28),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7732 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4815 u93 93)⟩,⟨⟨(R u71 Z742 71),Z5776,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z6822,Z1762,Z1762⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4944⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5342,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6004,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2073 104),(R Z7131 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3413⟩,⟨⟨(R u1 Z392 1),(R Z5563 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z6346,Z1288,Z1288⟩,⟨Z2344,Z7467,Z2344,Z2344⟩,Z4490⟩,⟨⟨(R u108 Z582 108),Z5680,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1652,Z6642,Z1652,Z1652⟩,⟨(R Z2634 u179 179),Z7800,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4835⟩,⟨⟨Z796,(R Z5822 u127 127),Z796,Z796⟩,⟨Z1821,Z6856,Z1821,Z1821⟩,(R u121 Z2950 121),Z5010⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z6090,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7200 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3503⟩,⟨⟨Z459,(R (R (R Z5583 u93 93) u117 117) u127 127),Z459,Z459⟩,⟨(R u91 Z1378 91),(R Z6412 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R Z7588 u28 28),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z4686⟩,⟨⟨Z626,(R Z5701 u127 127),Z626,Z626⟩,⟨(R u65 Z1701 65),Z6724,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2680,Z4861⟩,⟨⟨(R u1 Z825 1),Z5845,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6890,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u57 Z3020 57),Z5045⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5401,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R Z1127 u94 94),Z6188,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7265,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3823⟩,⟨⟨Z485,Z5625,Z485,Z485⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6486 u116 116),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u104 Z2495 104),Z7622,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R Z4780 u117 117)⟩,⟨⟨Z679,(R Z5742 u127 127),Z679,Z679⟩,⟨Z1741,(R Z6769 u28 28),Z1741,Z1741⟩,Z2826,Z4889⟩,⟨⟨(R u84 Z894 84),(R Z5864 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1951 104),(R Z6972 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 Z3204 126),(R Z5233 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5305,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z5980,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),Z7089,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3323⟩,⟨⟨(R u71 Z361 71),(R Z5526 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z6286 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2282 108),Z7428,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z4274⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5648 u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1614,(R (R Z6564 u28 28) u116 116),Z1614,Z1614⟩,⟨Z2596,(R (R Z7746 u28 28) u116 116),Z2596,Z2596⟩,(R Z4820 u93 93)⟩,⟨⟨(R u71 Z749 71),Z5780,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z6829 u28 28),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,(R u104 Z2912 104),Z4950⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5348 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z6024 u116 116),Z1023,Z1023⟩,⟨(R u104 Z2078 104),Z7145,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R Z5567 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6358,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2377 126),Z7495,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4510 u127 127)⟩,⟨⟨Z586,Z5687,Z586,Z586⟩,⟨(R Z1656 u94 94),Z6672,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7817 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4841⟩,⟨⟨Z801,(R Z5828 u117 117),Z801,Z801⟩,⟨(R (R (R Z1839 u40 40) u44 44) u164 164),Z6863,(R (R (R Z1839 u40 40) u44 44) u164 164),(R (R (R Z1839 u40 40) u44 44) u164 164)⟩,(R u121 Z2958 121),Z5018⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5380,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6114,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z7220,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3641⟩,⟨⟨Z467,Z5592,Z467,Z467⟩,⟨(R (R u91 Z1389 91) u123 123),Z6440,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2434 107),(R Z7594 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4735⟩,⟨⟨(R Z647 u69 69),Z5705,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1713,Z6740,Z1713,Z1713⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4866⟩,⟨⟨(R u65 Z849 65),Z5850,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,(R Z6899 u116 116),Z1908,Z1908⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z290,Z5406,Z290,Z290⟩,⟨(R u23 (R u7 Z1137 7) 23),Z6202,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u107 Z2230 107),(R Z7276 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3974⟩,⟨⟨Z489,Z5629,Z489,Z489⟩,⟨(R u84 Z1435 84),(R Z6496 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,(R Z7646 u28 28),Z2507,Z2507⟩,Z4788⟩,⟨⟨Z691,(R Z5748 u117 117),Z691,Z691⟩,⟨Z1749,Z6785,Z1749,Z1749⟩,Z2836,(R Z4893 u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z5868 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1961 104),(R Z6995 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3231,(R Z5243 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5266,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),Z5956,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1968,(R Z7020 u116 116),Z1968,Z1968⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z295 u69 69),(R Z5413 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z6232,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7326,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z4026⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),Z5635,(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6522,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z7687 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4794⟩,⟨⟨(R Z702 u94 94),Z5768,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,(R Z6808 u28 28),Z1755,Z1755⟩,(R (R Z2874 u87 87) u117 117),(R Z4899 u117 117)⟩⟩,⟨⟨⟨Z35,Z5310,Z35,Z35⟩,⟨(R u84 Z1004 84),(R Z5990 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2064 104),Z7112,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3355⟩,⟨⟨(R u71 Z366 71),(R (R Z5541 u93 93) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z6304,Z1235,Z1235⟩,⟨Z2295,(R Z7446 u28 28),Z2295,Z2295⟩,(R Z4414 u93 93)⟩,⟨⟨Z551,Z5661,Z551,Z551⟩,⟨Z1638,Z6576,Z1638,Z1638⟩,⟨(R Z2612 u116 116),(R (R Z7757 u28 28) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨Z774,(R (R Z5785 u117 117) u127 127),Z774,Z774⟩,⟨Z1797,(R Z6841 u28 28),Z1797,Z1797⟩,(R u57 Z2939 57),Z4985⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5358,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z6052,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2083,(R Z7170 u116 116),Z2083,Z2083⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R Z5575 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z6374,Z1338,Z1338⟩,⟨(R u126 Z2388 126),Z7549,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z4570⟩,⟨⟨(R u108 Z591 108),(R Z5694 u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u1 Z1672 1),Z6713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,Z4846⟩,⟨⟨Z807,(R Z5833 u117 117),Z807,Z807⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6883 u116 116),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u121 Z2963 121),Z5034⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5394,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1114,Z6138,Z1114,Z1114⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7232,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3651⟩,⟨⟨Z478,Z5606,Z478,Z478⟩,⟨(R u91 Z1421 91),Z6452,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),Z7606,(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,Z4745⟩,⟨⟨Z653,Z5730,Z653,Z653⟩,⟨Z1726,Z6749,Z1726,Z1726⟩,(R u126 Z2812 126),Z4881⟩,⟨⟨Z864,(R Z5856 u127 127),Z864,Z864⟩,⟨(R (R Z1923 u69 69) u117 117),Z6925,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5290,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z915,Z5964,Z915,Z915⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7069,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z319 71),(R Z5509 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u23 Z1184 23),Z6248,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7404,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R Z4046 u127 127)⟩,⟨⟨(R (R (R (R Z519 u3 3) u15 15) u27 27) u43 43),Z5641,(R (R (R (R Z519 u3 3) u15 15) u27 27) u43 43),(R (R (R (R Z519 u3 3) u15 15) u27 27) u43 43)⟩,⟨Z1553,(R Z6536 u28 28),Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z7696 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4798 u127 127)⟩,⟨⟨(R u71 Z736 71),Z5772,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,(R Z6816 u116 116),Z1759,Z1759⟩,Z2878,Z4929⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5336 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z5998,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2070 104),(R Z7126 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3373⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5549 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1271 121),Z6322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7461,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z4466 u127 127)⟩,⟨⟨Z577,Z5669,Z577,Z577⟩,⟨Z1649,Z6606,Z1649,Z1649⟩,⟨Z2621,(R Z7774 u116 116),Z2621,Z2621⟩,Z4830⟩,⟨⟨Z787,Z5817,Z787,Z787⟩,⟨(R u107 Z1808 107),Z6848,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2946 57),(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5366,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z6062 u28 28),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z7192 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471⟩,⟨⟨Z452,(R (R Z5580 u93 93) u127 127),Z452,Z452⟩,⟨(R u91 Z1372 91),Z6406,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2394 126),(R Z7578 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4654⟩,⟨⟨Z609,(R Z5698 u117 117),Z609,Z609⟩,⟨(R u65 Z1695 65),Z6718,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2674,Z4856⟩,⟨⟨(R u1 Z814 1),(R Z5837 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,(R u126 (R u121 Z2997 121) 126),Z5039⟩⟩,⟨⟨⟨Z267,Z5398,Z267,Z267⟩,⟨(R Z1123 u94 94),Z6176,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 Z2177 108),(R Z7250 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3756⟩,⟨⟨Z482,Z5614,Z482,Z482⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6468,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z7616 u116 116),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,(R Z4750 u127 127)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5738,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1736,Z6757,Z1736,Z1736⟩,(R u126 Z2818 126),Z4886⟩,⟨⟨(R Z888 u20 20),Z5860,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6961 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3200 126),(R Z5223 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5299 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z5974,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2019 71),Z7075,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),(R Z5519 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z6262,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2279 108),Z7416,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z4098⟩,⟨⟨(R u107 Z526 107),Z5645,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u91 Z1585 91),(R Z6548 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7739 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4816 u93 93)⟩,⟨⟨(R u71 Z745 71),Z5777,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z6823,Z1763,Z1763⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4945⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6008,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2075 104),(R Z7134 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3415⟩,⟨⟨(R u1 Z396 1),(R Z5564 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6348,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2345,(R Z7472 u116 116),Z2345,Z2345⟩,Z4494⟩,⟨⟨Z583,Z5682,Z583,Z583⟩,⟨(R Z1653 u94 94),(R Z6646 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2651,(R Z7801 u116 116),Z2651,Z2651⟩,Z4836⟩,⟨⟨Z797,Z5825,Z797,Z797⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,(R u121 Z2951 121),(R Z5011 u127 127)⟩⟩,⟨⟨⟨Z141,Z5376,Z141,Z141⟩,⟨Z1082,(R Z6094 u116 116),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7205 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3505⟩,⟨⟨Z461,(R Z5584 u93 93),Z461,Z461⟩,⟨(R u91 Z1379 91),Z6416,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u107 Z2428 107),(R Z7589 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4702⟩,⟨⟨Z629,(R Z5702 u117 117),Z629,Z629⟩,⟨(R u65 Z1704 65),Z6732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2683,Z4862⟩,⟨⟨(R u65 Z843 65),(R Z5846 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z6891 u28 28),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,(R u57 Z3029 57),(R Z5046 u127 127)⟩⟩,⟨⟨⟨Z285,(R Z5402 u127 127),Z285,Z285⟩,⟨(R Z1128 u94 94),Z6192,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7269,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3854⟩,⟨⟨Z486,Z5626,Z486,Z486⟩,⟨(R u84 Z1431 84),(R Z6488 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7632 u116 116),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z4782⟩,⟨⟨Z680,Z5744,Z680,Z680⟩,⟨Z1743,Z6780,Z1743,Z1743⟩,Z2827,(R Z4890 u117 117)⟩,⟨⟨Z895,(R (R Z5865 u117 117) u127 127),Z895,Z895⟩,⟨(R u104 Z1953 104),(R Z6982 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 Z3205 126),Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5306 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z5982,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2057 104),(R Z7097 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3325⟩,⟨⟨(R u71 Z362 71),(R Z5529 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),(R Z6288 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2284 108),Z7433,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z4286⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5649 u117 117) u127 127),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6566 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),(R Z7747 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4821 u93 93)⟩,⟨⟨(R u71 Z751 71),Z5781,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6831,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u104 Z2914 104),(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5350,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1024 23),Z6026,(R u23 Z1024 23),(R u23 Z1024 23)⟩,⟨(R u104 Z2079 104),(R Z7150 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3427⟩,⟨⟨(R u65 Z421 65),(R (R Z5568 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z6360,Z1322,Z1322⟩,⟨(R u126 Z2380 126),(R Z7502 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4514⟩,⟨⟨(R u108 Z587 108),Z5688,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1658 u94 94),(R Z6702 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7830 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4842⟩,⟨⟨Z803,Z5829,Z803,Z803⟩,⟨(R u104 Z1845 104),Z6866,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z2959 121),Z5019⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z5381 u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6120,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2136,Z7221,Z2136,Z2136⟩,Z3642⟩,⟨⟨Z470,Z5593,Z470,Z470⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6442 u116 116),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u107 Z2438 107),(R (R Z7595 u28 28) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z4737 u93 93)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z5706 u127 127),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1717,Z6741,Z1717,Z1717⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4867 u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z5852 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u69 69),Z6900,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5407 u127 127),Z291,Z291⟩,⟨(R u23 (R u7 Z1139 7) 23),Z6206,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u107 Z2233 107),(R Z7292 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3986⟩,⟨⟨Z490,Z5630,Z490,Z490⟩,⟨(R u84 Z1437 84),Z6500,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2509 57),(R Z7649 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4789⟩,⟨⟨Z693,Z5750,Z693,Z693⟩,⟨Z1750,Z6786,Z1750,Z1750⟩,(R u23 Z2838 23),Z4895⟩,⟨⟨(R u84 Z902 84),(R Z5869 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1962 104),(R Z6998 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5270,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z5958,Z907,Z907⟩,⟨Z1975,(R Z7043 u28 28),Z1975,Z1975⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z296 u69 69),(R (R Z5414 u117 117) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z6236,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7337,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z4030⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z5636,(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6526 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z7689 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4795 u117 117)⟩,⟨⟨(R Z703 u94 94),Z5769,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,Z6810,Z1756,Z1756⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z4900 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5312 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R Z5992 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z2067 104),(R Z7116 u116 116),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3357⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5543 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),Z6308,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z7450 u28 28),Z2310,Z2310⟩,Z4422⟩,⟨⟨Z557,(R Z5662 u127 127),Z557,Z557⟩,⟨Z1639,(R Z6594 u116 116),Z1639,Z1639⟩,⟨Z2613,(R Z7758 u28 28),Z2613,Z2613⟩,Z4826⟩,⟨⟨Z777,Z5786,Z777,Z777⟩,⟨(R u107 Z1799 107),(R Z6845 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u57 Z2940 57),Z4986⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5360,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6054,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2089 57),(R Z7172 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3445⟩,⟨⟨Z436,(R (R Z5577 u93 93) u117 117),Z436,Z436⟩,⟨(R Z1339 u94 94),Z6390,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2390 126),Z7567,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4582⟩,⟨⟨(R u108 Z592 108),Z5695,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1689 65),Z6714,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,Z4847⟩,⟨⟨Z809,(R (R Z5834 u117 117) u127 127),Z809,Z809⟩,⟨(R u104 Z1857 104),Z6884,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R u121 Z2964 121) u123 123),(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5395,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1115,(R Z6162 u116 116),Z1115,Z1115⟩,⟨(R u108 Z2166 108),Z7237,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3661⟩,⟨⟨Z479,Z5610,Z479,Z479⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6454 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7610 u116 116),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z4746⟩,⟨⟨Z654,(R Z5731 u127 127),Z654,Z654⟩,⟨Z1729,Z6751,Z1729,Z1729⟩,(R u126 Z2813 126),(R Z4882 u127 127)⟩,⟨⟨Z869,(R Z5857 u117 117),Z869,Z869⟩,⟨Z1924,Z6939,Z1924,Z1924⟩,(R u126 Z3195 126),Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5291 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5968,Z917,Z917⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7072 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z5511 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u23 Z1191 23),Z6252,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7409 u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z4058⟩,⟨⟨(R u91 Z522 91),(R Z5642 u127 127),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1557,(R Z6538 u28 28),Z1557,Z1557⟩,⟨Z2560,(R Z7710 u116 116),Z2560,Z2560⟩,(R Z4813 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5773 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,Z6818,Z1760,Z1760⟩,Z2885,Z4935⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5338 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),Z6000,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z2071 104),(R Z7129 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3375⟩,⟨⟨Z387,(R Z5561 u93 93),Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6338,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7465,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4470⟩,⟨⟨(R u108 Z579 108),Z5670,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1650,Z6618,Z1650,Z1650⟩,⟨Z2623,(R Z7780 u116 116),Z2623,Z2623⟩,Z4832⟩,⟨⟨Z790,Z5820,Z790,Z790⟩,⟨Z1814,Z6849,Z1814,Z1814⟩,(R u57 Z2947 57),Z5000⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5371,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z6070,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z7194,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨Z453,(R (R Z5581 u93 93) u117 117),Z453,Z453⟩,⟨(R u91 Z1373 91),Z6408,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2401,Z7582,Z2401,Z2401⟩,Z4666⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5699,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1698 65),Z6720,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2677,Z4857⟩,⟨⟨(R u1 Z817 1),Z5841,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6888,Z1879,Z1879⟩,(R u126 (R u121 Z2998 121) 126),Z5040⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5399 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1124 u94 94),Z6182,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,(R (R Z7255 u28 28) u116 116),Z2187,Z2187⟩,Z3795⟩,⟨⟨Z483,Z5615,Z483,Z483⟩,⟨(R u91 Z1426 91),Z6472,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2489 104),Z7617,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z4770 u93 93)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5740,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1739,(R Z6762 u116 116),Z1739,Z1739⟩,(R Z2821 u117 117),Z4887⟩,⟨⟨(R u84 Z891 84),(R Z5861 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6964,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126),(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5301,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5976,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u71 Z2021 71),Z7076,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3321⟩,⟨⟨(R u71 Z331 71),(R Z5522 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1221 84),Z6266,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2280 108),Z7417,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z4102⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5646 u127 127),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z6560 u28 28),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7740 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4818 u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5778 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z6827 u116 116),Z1764,Z1764⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z4947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5345,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6020,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2076 104),(R (R Z7135 u28 28) u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3422⟩,⟨⟨(R u1 Z398 1),(R (R Z5565 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6352,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2346,(R Z7477 u116 116),Z2346,Z2346⟩,(R Z4498 u117 117)⟩,⟨⟨Z584,Z5685,Z584,Z584⟩,⟨(R Z1654 u94 94),Z6650,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2658,Z7802,Z2658,Z2658⟩,(R Z4837 u127 127)⟩,⟨⟨Z798,Z5826,Z798,Z798⟩,⟨Z1828,(R Z6861 u116 116),Z1828,Z1828⟩,(R u121 Z2952 121),Z5013⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z5377,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1088,Z6100,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7216,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3613⟩,⟨⟨Z462,(R (R Z5586 u93 93) u127 127),Z462,Z462⟩,⟨(R u91 Z1381 91),Z6422,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R Z7590 u28 28),Z2429,Z2429⟩,(R Z4706 u127 127)⟩,⟨⟨Z632,(R Z5703 u117 117),Z632,Z632⟩,⟨Z1706,Z6735,Z1706,Z1706⟩,(R Z2690 u20 20),Z4863⟩,⟨⟨(R u65 Z845 65),(R Z5848 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z6892,Z1899,Z1899⟩,Z3071,(R Z5047 u117 117)⟩⟩,⟨⟨⟨Z287,Z5403,Z287,Z287⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z6194 u28 28),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7270 u116 116),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3866⟩,⟨⟨Z487,Z5627,Z487,Z487⟩,⟨Z1432,Z6492,Z1432,Z1432⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7633 u28 28),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z4786⟩,⟨⟨Z683,Z5745,Z683,Z683⟩,⟨Z1744,Z6782,Z1744,Z1744⟩,Z2830,Z4891⟩,⟨⟨Z897,Z5866,Z897,Z897⟩,⟨(R u104 Z1954 104),Z6985,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 Z3207 126),Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5307 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5984,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2058 104),Z7100,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3351⟩,⟨⟨(R u71 Z363 71),(R Z5530 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z6292,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2286 108),Z7437,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z4306⟩,⟨⟨Z546,Z5650,Z546,Z546⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6568 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),(R Z7751 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z758,(R Z5782 u127 127),Z758,Z758⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z6832,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,(R u104 Z2920 104),(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5351 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1025 23),Z6028,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u104 Z2080 104),Z7155,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3428⟩,⟨⟨(R u65 Z422 65),(R Z5569 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z6362 u28 28),Z1328,Z1328⟩,⟨(R u126 Z2382 126),Z7506,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z4530⟩,⟨⟨(R u108 Z588 108),Z5691,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1659,Z6708,Z1659,Z1659⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7832 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4843⟩,⟨⟨Z804,Z5830,Z804,Z804⟩,⟨Z1848,(R Z6867 u116 116),Z1848,Z1848⟩,(R u121 Z2960 121),(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z5390,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1103,Z6126,Z1103,Z1103⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7225 u116 116),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3644⟩,⟨⟨Z472,(R Z5594 u117 117),Z472,Z472⟩,⟨(R (R u91 Z1391 91) u123 123),Z6446,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u107 Z2440 107),(R Z7596 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4739⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5707 u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1720,Z6742,Z1720,Z1720⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4876⟩,⟨⟨(R u65 Z853 65),(R Z5853 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6902,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z292,Z5409,Z292,Z292⟩,⟨(R u23 (R u7 Z1141 7) 23),Z6222,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7300,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z4002⟩,⟨⟨Z491,(R Z5631 u127 127),Z491,Z491⟩,⟨(R u84 Z1438 84),Z6502,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2512 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4791⟩,⟨⟨Z696,(R Z5752 u127 127),Z696,Z696⟩,⟨Z1752,(R Z6791 u116 116),Z1752,Z1752⟩,(R u23 Z2840 23),Z4896⟩,⟨⟨(R u84 Z903 84),(R (R Z5870 u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1963 104),(R (R Z6999 u28 28) u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5275,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5960,Z909,Z909⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7051 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z297 u69 69),Z5415,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z6240,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7355 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z4038⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),(R Z5637 u127 127),(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6532,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),(R Z7690 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4796⟩,⟨⟨(R Z704 u94 94),(R Z5770 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,Z6811,Z1757,Z1757⟩,(R (R Z2876 u87 87) u127 127),Z4901⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5328 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5994,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2068 104),Z7121,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3359⟩,⟨⟨(R u71 Z368 71),(R Z5544 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6310 u28 28),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7451 u28 28) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4450⟩,⟨⟨Z574,Z5664,Z574,Z574⟩,⟨Z1640,Z6600,Z1640,Z1640⟩,⟨Z2619,(R (R Z7768 u28 28) u116 116),Z2619,Z2619⟩,Z4827⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5787 u127 127),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u107 Z1802 107),(R (R Z6846 u28 28) u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u57 Z2941 57),Z4988⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5361,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z6058,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R Z7178 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3469⟩,⟨⟨Z440,(R Z5578 u93 93),Z440,Z440⟩,⟨(R Z1340 u94 94),Z6400,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2391 126),(R Z7568 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4646 u127 127)⟩,⟨⟨Z593,Z5696,Z593,Z593⟩,⟨(R u65 Z1692 65),Z6715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2671,(R Z4848 u127 127)⟩,⟨⟨Z810,Z5835,Z810,Z810⟩,⟨(R u108 Z1859 108),Z6885,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 (R u121 Z2992 121) 126),Z5036⟩⟩,⟨⟨⟨Z189,(R Z5396 u127 127),Z189,Z189⟩,⟨Z1118,(R Z6164 u116 116),Z1118,Z1118⟩,⟨(R u108 Z2173 108),Z7247,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3663⟩,⟨⟨Z480,Z5611,Z480,Z480⟩,⟨(R u91 Z1423 91),(R Z6456 u28 28),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7611,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4748⟩,⟨⟨Z657,Z5736,Z657,Z657⟩,⟨Z1732,(R Z6754 u28 28),Z1732,Z1732⟩,(R u126 Z2815 126),Z4883⟩,⟨⟨Z873,(R Z5858 u117 117),Z873,Z873⟩,⟨Z1931,Z6940,Z1931,Z1931⟩,(R u126 Z3197 126),Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),Z5970,(R (R (R Z941 u3 3) u20 20) u27 27),(R (R (R Z941 u3 3) u20 20) u27 27)⟩,⟨(R u71 Z2016 71),Z7073,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨(R u71 Z322 71),(R Z5513 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R Z6256 u28 28),Z1197,Z1197⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7411,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z4074⟩,⟨⟨(R u107 Z523 107),(R Z5643 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u23 Z1562 23),(R Z6542 u28 28),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2576,(R Z7716 u116 116),Z2576,Z2576⟩,(R Z4814 u93 93)⟩,⟨⟨(R u71 Z740 71),Z5774,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R Z6819 u28 28),Z1761,Z1761⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4940⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5340,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6002,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2072 104),(R Z7130 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3376⟩,⟨⟨(R u1 Z389 1),(R (R Z5562 u93 93) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6342 u116 116),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2342,(R Z7466 u116 116),Z2342,Z2342⟩,Z4486⟩,⟨⟨(R u108 Z581 108),(R Z5671 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1651,(R Z6622 u116 116),Z1651,Z1651⟩,⟨Z2632,(R Z7796 u116 116),Z2632,Z2632⟩,Z4833⟩,⟨⟨Z794,Z5821,Z794,Z794⟩,⟨Z1818,(R Z6854 u116 116),Z1818,Z1818⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5374,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z6074,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z7195,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489⟩,⟨⟨Z456,(R (R Z5582 u93 93) u117 117),Z456,Z456⟩,⟨(R u91 Z1375 91),(R Z6410 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2404,Z7587,Z2404,Z2404⟩,Z4674⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5700,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1700 65),(R Z6721 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2678,Z4860⟩,⟨⟨(R u1 Z823 1),(R Z5842 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6889,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u57 Z3019 57),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5400,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R Z1126 u94 94),Z6184,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7256 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3799⟩,⟨⟨Z484,(R Z5616 u127 127),Z484,Z484⟩,⟨(R u91 (R u84 Z1428 84) 91),Z6484,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7621 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z4776⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5741,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1740,Z6764,Z1740,Z1740⟩,Z2825,(R Z4888 u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5862 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6965,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3202 126),(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5303 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),Z5978,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2022 71),(R Z7080 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3322⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5525 u93 93),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1223,Z6272,Z1223,Z1223⟩,⟨(R u108 Z2281 108),(R Z7421 u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z4246⟩,⟨⟨(R u107 Z532 107),(R Z5647 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1606,(R (R Z6562 u28 28) u116 116),Z1606,Z1606⟩,⟨Z2592,(R Z7741 u28 28),Z2592,Z2592⟩,(R Z4819 u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5779 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6828,Z1765,Z1765⟩,(R u104 Z2907 104),Z4949⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5346,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6022 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2077 104),(R Z7136 u28 28),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3424⟩,⟨⟨(R u65 Z415 65),(R Z5566 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6354,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2347,(R Z7491 u28 28),Z2347,Z2347⟩,Z4506⟩,⟨⟨(R u108 Z585 108),(R Z5686 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1655 u94 94),Z6652,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7815 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4839⟩,⟨⟨Z800,(R Z5827 u127 127),Z800,Z800⟩,⟨Z1834,Z6862,Z1834,Z1834⟩,(R u121 Z2953 121),Z5016⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z5379,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6112,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),(R Z7217 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3633⟩,⟨⟨Z466,Z5588,Z466,Z466⟩,⟨(R u91 Z1384 91),Z6428,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u107 Z2432 107),(R Z7591 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R Z4726 u127 127)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5704 u117 117) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1712,(R Z6738 u28 28),Z1712,Z1712⟩,Z2735,Z4865⟩,⟨⟨(R u65 Z847 65),(R (R Z5849 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6894,Z1902,Z1902⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z5049⟩⟩,⟨⟨⟨Z288,Z5405,Z288,Z288⟩,⟨(R u23 (R u7 Z1135 7) 23),Z6200,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7271,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3868⟩,⟨⟨Z488,(R Z5628 u117 117),Z488,Z488⟩,⟨(R u84 Z1434 84),(R Z6494 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u104 Z2500 104),Z7637,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4787⟩,⟨⟨Z689,(R Z5746 u127 127),Z689,Z689⟩,⟨Z1746,(R Z6783 u28 28),Z1746,Z1746⟩,(R u23 Z2832 23),Z4892⟩,⟨⟨Z899,(R Z5867 u127 127),Z899,Z899⟩,⟨Z1957,(R Z6994 u28 28),Z1957,Z1957⟩,(R u126 (R Z3210 u94 94) 126),Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5308 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z5986,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2059 104),Z7101,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3352⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5531 u93 93) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1228,Z6298,Z1228,Z1228⟩,⟨(R u108 Z2287 108),(R Z7442 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R Z4310 u127 127)⟩,⟨⟨Z547,(R Z5651 u127 127),Z547,Z547⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6570,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),(R (R Z7752 u28 28) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4823 u93 93)⟩,⟨⟨Z770,(R Z5783 u117 117),Z770,Z770⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z6837 u116 116),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,(R u104 Z2924 104),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5355,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z6034,Z1032,Z1032⟩,⟨(R u104 Z2081 104),(R Z7156 u116 116),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3430⟩,⟨⟨(R u65 Z424 65),(R Z5570 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),(R Z6364 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2384 126),(R Z7512 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4562⟩,⟨⟨Z589,(R Z5692 u127 127),Z589,Z589⟩,⟨(R u1 Z1663 1),(R Z6710 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2665 u123 123),Z4844⟩,⟨⟨Z805,(R Z5831 u127 127),Z805,Z805⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6868,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u121 Z2961 121),Z5029⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5391,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1105,(R Z6130 u28 28),Z1105,Z1105⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7226,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3647⟩,⟨⟨Z473,Z5596,Z473,Z473⟩,⟨(R (R u91 Z1392 91) u123 123),Z6448,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2451 u127 127),Z7599,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4741⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5715,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1723,Z6745,Z1723,Z1723⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4877⟩,⟨⟨(R u65 Z854 65),Z5854,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6907 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u108 Z3116 108),(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨Z293,Z5410,Z293,Z293⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z6226 u116 116),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7310 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z4010⟩,⟨⟨Z492,Z5632,Z492,Z492⟩,⟨(R u84 Z1440 84),Z6506,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2518 57),(R Z7651 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4792⟩,⟨⟨(R Z699 u94 94),Z5762,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1753,(R Z6796 u28 28),Z1753,Z1753⟩,Z2857,(R Z4897 u127 127)⟩,⟨⟨(R u84 Z904 84),(R (R Z5871 u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1965 104),(R Z7000 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),Z5256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27087 ok27087)
