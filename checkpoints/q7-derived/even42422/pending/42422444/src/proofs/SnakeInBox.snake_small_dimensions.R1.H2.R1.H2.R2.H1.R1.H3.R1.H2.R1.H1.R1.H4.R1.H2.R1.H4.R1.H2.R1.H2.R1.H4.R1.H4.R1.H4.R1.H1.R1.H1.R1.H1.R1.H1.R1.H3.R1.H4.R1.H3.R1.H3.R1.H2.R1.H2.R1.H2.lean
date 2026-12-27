import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s24877 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960491614280) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 675616911396012040) (lf 1400875) (lf 1400875)) (node (lf 15772377291) (lf 7305649331493499338784) (lf 15772377291) (lf 15772377291)) (lf 16510730430)) (node (node (lf 385041) (lf 8264979109117012951084) (lf 385041) (lf 385041)) (node (lf 4362477585) (lf 101166075904008) (lf 4362477585) (lf 4362477585)) (node (lf 66526426882121) (lf 999900283486847014) (lf 66526426882121) (lf 66526426882121)) (lf 3309873)) (node (node (lf 14563860629) (lf 8412724203990356328502) (lf 14563860629) (lf 14563860629)) (node (lf 12819325099) (lf 1044957166320730120) (lf 12819325099) (lf 12819325099)) (lf 15369789603) (lf 3440993)) (node (node (lf 10625756967207516225552) (lf 1026930672914841672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530236715075) (lf 828750302298767380) (lf 55530236715075) (lf 55530236715075)) (lf 61030076833871) (lf 1116987274648551468))) (node (node (node (lf 1597575) (lf 123154362794070) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 693635708220506120) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7305793446681575456800) (lf 6375989323) (lf 6375989323)) (lf 3227913)) (node (node (lf 1433735) (lf 1008900880974135340) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1044926379994693640) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1071957878195994672) (lf 50033349713947) (lf 50033349713947)) (lf 3522875)) (node (node (lf 6107389979) (lf 900822185827434554) (lf 6107389979) (lf 6107389979)) (node (lf 35738356211743) (lf 8559955859918876213260) (lf 35738356211743) (lf 35738356211743)) (lf 127558718603428) (lf 3441003)) (node (node (lf 11476967587) (lf 1117002666804559944) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 891794095449096212) (lf 56630687899719) (lf 56630687899719)) (lf 1007735) (lf 1026920779927552054))) (node (node (node (lf 4630683653) (lf 1117012562409111563) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 792716001010696200) (lf 11611234445) (lf 11611234445)) (node (lf 12396644407632502259728) (lf 7453250307880231714852) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927)) (node (node (lf 10805715085) (lf 1116987273641771052) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 104465953177608) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 130854232637520) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 2214764557) (lf 1008908577958264890) (lf 2214764557) (lf 2214764557)) (node (lf 7084410014100092207262) (lf 6272631652368769122316) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 66527500755017) (lf 3424633)) (node (node (lf 6778298373) (lf 8634085152666482901082) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453641) (lf 828753600967917590) (lf 44535120453641) (lf 44535120453641)) (lf 135255098540210) (lf 981886979388424203))) (node (node (node (lf 9740205138888510980100) (lf 128649974824971) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 999883785980035080) (lf 7449600047) (lf 7449600047)) (node (lf 14094467220) (lf 8560181053094384680996) (lf 14094467220) (lf 14094467220)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 900819986804178998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 999906875724562440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517712) (lf 3359063)) (node (node (lf 4228112407) (lf 105559962075200) (lf 4228112407) (lf 4228112407)) (node (lf 869299194036617376) (lf 8191120057635816423436) (lf 869299194036617376) (lf 869299194036617376)) (lf 109412288176133265261609002) (lf 9060401163)) (node (node (lf 100066766635142) (lf 1117021358502264934) (lf 100066766635142) (lf 100066766635142)) (node (lf 128107668906183) (lf 7453223280784909303834) (lf 128107668906183) (lf 128107668906183)) (lf 136904835801273) (lf 900825483422728203)))) (node (node (node (node (lf 286731) (lf 981894679258415176) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 765688905285599240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13624713357) (lf 7305658338692754096160) (lf 13624713357) (lf 13624713357)) (lf 3195139)) (node (node (lf 385031) (lf 8043645201829859950636) (lf 385031) (lf 385031)) (node (lf 106114751766673) (lf 972867685371379720) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 891803991053746214) (lf 16711950553) (lf 16711950553)) (lf 3473717)) (node (node (lf 12416458901) (lf 1026920777444524086) (lf 12416458901) (lf 12416458901)) (node (lf 12550758555) (lf 6051198665889813790732) (lf 12550758555) (lf 12550758555)) (lf 1876069) (lf 3375461)) (node (node (lf 12953329809) (lf 8265123239698251857992) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 738671708118220820) (lf 1614019) (lf 1614019)) (lf 13503516619794991923246) (lf 837769590141796363))) (node (node (node (lf 1335443) (lf 6845808651) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 101165002031112) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 8191246169420499304480) (lf 7449862223) (lf 7449862223)) (lf 3195149)) (node (node (lf 1695919) (lf 1116987273641639980) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 882798990016725000) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584816600607743361050) (lf 972874282441506864) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3350935)) (node (node (lf 120409073901723) (lf 900822186901176378) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 6051225687487578062860) (lf 12953575611) (lf 12953575611)) (lf 61029942616103) (lf 3309935)) (node (node (lf 12013854883) (lf 119853613269078) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 8781541973183208931348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1007715) (lf 1053942377423388726))) (node (node (node (lf 11074183301) (lf 123154362843232) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 82468740972552) (lf 11611185293) (lf 11611185293)) (node (lf 12470404365078690807826) (lf 792723699739787300) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3195163)) (node (node (lf 1204243) (lf 8043618185729653817398) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 12348686344) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 7969885260326791331908) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 1279072873855795220) (lf 8634103149472806371386) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 175926223028256) (lf 7453223273088327909388) (lf 175926223028256) (lf 175926223028256)) (lf 8121032805) (lf 3539321)) (node (node (lf 125355869642914) (lf 9150612001129799385178) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852101) (lf 8560036930209727168534) (lf 48933703852101) (lf 48933703852101)) (lf 8121147447) (lf 1008908580441292858))) (node (node (node (lf 352267) (lf 1117021358502264843) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 792721498568917000) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 828755801064947750) (lf 52232775721031) (lf 52232775721031)) (lf 3457321)) (node (node (lf 1220755) (lf 900819987877920822) (lf 1220755) (lf 1220755)) (node (lf 9076653868811560468630) (lf 972886377069330440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025179297) (lf 3178841)) (node (node (lf 10805829783) (lf 8634058116775067467840) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 882782498147827724) (lf 5570601027) (lf 5570601027)) (lf 131407411962059) (lf 819749693805658123)) (node (node (lf 2617548809) (lf 747680009770287126) (lf 2617548809) (lf 2617548809)) (node (lf 127556839325892) (lf 828755800259641370) (lf 127556839325892) (lf 127556839325892)) (lf 1007723) (lf 981890277923356683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930675532202056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 882782497342062600) (lf 129205167055019) (lf 129205167055019)) (node (lf 13557596300) (lf 7305703374689027883040) (lf 13557596300) (lf 13557596300)) (lf 3318163)) (node (node (lf 1187979) (lf 9150449846254446313516) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 101166210138120) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2040025) (lf 972868784883367974) (lf 2040025) (lf 2040025)) (lf 3408183)) (node (node (lf 101165808402580) (lf 1116992771199909942) (lf 101165808402580) (lf 101165808402580)) (node (lf 102816351084699) (lf 828743704692031500) (lf 102816351084699) (lf 102816351084699)) (lf 13134568226422340206660) (lf 3539301)) (node (node (lf 1008911880453079184) (lf 9150566955237920948296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369576645) (lf 7453250299084138692628) (lf 15369576645) (lf 15369576645)) (lf 1958095) (lf 900819990360948790))) (node (node (node (lf 872488965) (lf 136348770959446) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292748) (lf 81369229328392) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 828753601907441700) (lf 14966972615) (lf 14966972615)) (lf 3162383)) (node (node (lf 3288473613) (lf 9150566939844758159404) (lf 3288473613) (lf 3288473613)) (node (lf 169328146415636) (lf 972870983906312200) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245001371) (lf 107764488208452) (lf 122610245001371) (lf 122610245001371)) (lf 3473729)) (node (node (lf 981886983952621706) (lf 1008908577555529786) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953575583) (lf 7010456379322219577356) (lf 12953575583) (lf 12953575583)) (lf 61029808136231) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 125351171489878) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 6125039690877872898070) (lf 113263053914246) (lf 113263053914246)) (lf 679987) (lf 1116992772475125814))) (node (node (node (lf 73735) (lf 1117015860944044043) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 747682203089190920) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 882806693040783396) (lf 14698569923) (lf 14698569923)) (lf 3375389)) (node (node (lf 10403094675) (lf 9150422830154240180278) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 130854232637448) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070879) (lf 1044942872669454404) (lf 14967070879) (lf 14967070879)) (lf 3244363)) (node (node (lf 1302559) (lf 900825484362317888) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 7305658327697637818380) (lf 12953575601) (lf 12953575601)) (lf 15638241481) (lf 3391869)) (node (node (lf 125355869642884) (lf 8634103170363527299168) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 7969885235038023893014) (lf 57729259970569) (lf 57729259970569)) (lf 2040055) (lf 102261426962443))) (node (node (node (lf 1400971) (lf 819749695953223724) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 891800691847462920) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 7969786164642314584102) (lf 52232641470487) (lf 52232641470487)) (lf 3309867)) (node (node (lf 10256632915856606773254) (lf 1026920777310191670) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 111056043720712) (lf 136352328261814) (lf 136352328261814)) (lf 15101264032) (lf 3391835)) (node (node (lf 12819095707) (lf 9150593972437638709312) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 7305586274501646270484) (lf 14161584323) (lf 14161584323)) (lf 130857656139978) (lf 900814492534374444)) (node (node (lf 7046750217) (lf 855775196920397862) (lf 7046750217) (lf 7046750217)) (node (lf 12175256455500754599946) (lf 1071957876719599642) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1007709) (lf 1026926277485690944)))) (node (node (node (node (lf 1335429) (lf 1053952273296474184) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 999876089398525960) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 909828290536620064) (lf 5436465223) (lf 5436465223)) (lf 3547567)) (node (node (lf 1695889) (lf 8412616112101741101100) (lf 1695889) (lf 1695889)) (node (lf 417827) (lf 909818389160312840) (lf 417827) (lf 417827)) (node (lf 16711885001) (lf 909820588586516522) (lf 16711885001) (lf 16711885001)) (lf 3391803)) (node (node (lf 118759605141652) (lf 8265006138411358617658) (lf 118759605141652) (lf 118759605141652)) (node (lf 1581229) (lf 7453151215494289850380) (lf 1581229) (lf 1581229)) (lf 13134568226422339960868) (lf 3457383)) (node (node (lf 2886000675) (lf 9150593976835685220424) (lf 2886000675) (lf 2886000675)) (node (lf 1613957) (lf 101165002522644) (lf 1613957) (lf 1613957)) (lf 1949928) (lf 1008906381149601846))) (node (node (node (lf 1409392645) (lf 1026940571136852058) (lf 1409392645) (lf 1409392645)) (node (lf 11879686315) (lf 693636807732150280) (lf 11879686315) (lf 11879686315)) (node (lf 53331750363153) (lf 7969741127546529169444) (lf 53331750363153) (lf 53331750363153)) (lf 3293455)) (node (node (lf 5435957257) (lf 9150593961442522431532) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 909823886718533640) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 1044943977549987910) (lf 120410617757850) (lf 120410617757850)) (lf 3195205)) (node (node (lf 2214813709) (lf 8412697184591615311930) (lf 2214813709) (lf 2214813709)) (node (lf 12819325103) (lf 6272613637970259607564) (lf 12819325103) (lf 12819325103)) (lf 1908841) (lf 3539315)) (node (node (lf 368677) (lf 136347495743574) (lf 368677) (lf 368677)) (node (lf 57729259987013) (lf 6493992586751244533782) (lf 57729259987013) (lf 57729259987013)) (lf 2023603) (lf 900822189384204346))) (node (node (node (lf 1237127) (lf 1117018059967332359) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 882790193923571720) (lf 4228243499) (lf 4228243499)) (node (lf 14564237461) (lf 1044936279626416164) (lf 14564237461) (lf 14564237461)) (lf 3490077)) (node (node (lf 12013723795) (lf 8412580088802280210486) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1044939574134423560) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 8560262136579375169606) (lf 53332690018337) (lf 53332690018337)) (lf 3244369)) (node (node (lf 6375612447) (lf 900825485436059712) (lf 6375612447) (lf 6375612447)) (node (lf 12953526449) (lf 7010528436916257636364) (lf 12953526449) (lf 12953526449)) (lf 1925227) (lf 3506557)) (node (node (lf 56628540137507) (lf 9150639026026098540640) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745161) (lf 828750302701420570) (lf 57730333745161) (lf 57730333745161)) (lf 1693419988264484952) (lf 1116994971229945914))) (node (node (node (lf 9731940485) (lf 8633895976193365557292) (lf 9731940485) (lf 9731940485)) (node (lf 3288719405) (lf 999887084514967560) (lf 3288719405) (lf 3288719405)) (node (lf 103367511405016791359471638) (lf 891813892429758502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440941)) (node (node (lf 12282159251) (lf 8265123229802647207990) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 127550328799240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7181492323) (lf 3539291)) (node (node (lf 14966841503) (lf 1053947873035337792) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 7305604288900155785236) (lf 15235342531) (lf 15235342531)) (lf 7315742821) (lf 1008900880973791243)) (node (node (lf 7046832137) (lf 1071947979034574886) (lf 7046832137) (lf 7046832137)) (node (lf 14698537163) (lf 972862187813601306) (lf 14698537163) (lf 14698537163)) (lf 16577847487) (lf 1116998269764829248))))) (node (node (node (node (node (lf 155653) (lf 981894675969933319) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 693631310173929480) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 738678305187987488) (lf 129207314800843) (lf 129207314800843)) (lf 16510599358)) (node (node (lf 253963) (lf 8412553061706957799468) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 891802890870751240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 1044936279760633894) (lf 66526963769417) (lf 66526963769417)) (lf 3375413)) (node (node (lf 12416458903) (lf 1008906378935009334) (lf 12416458903) (lf 12416458903)) (node (lf 12819325083) (lf 5534689831825006821388) (lf 12819325083) (lf 12819325083)) (lf 15772442819) (lf 3490145)) (node (node (lf 12953329823) (lf 109958008586312) (lf 12953329823) (lf 12953329823)) (node (lf 1459205866317692932) (lf 7305631310497920057364) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 13503516619794991923246) (lf 1116987273641295883))) (node (node (node (lf 1204363) (lf 123151745466379) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 720657306387382280) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 882793493264105504) (lf 7449731147) (lf 7449731147)) (lf 3260681)) (node (node (lf 1695879) (lf 1026915279752052780) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 1071947978161569800) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 882802289357127728) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 8043681238323460374586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8781316788803793485836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 125909249589412) (lf 3457387)) (node (node (lf 12013838499) (lf 9150639012831959007304) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 7969885233938512265236) (lf 56630687948871) (lf 56630687948871)) (lf 974947) (lf 100064618659894))) (node (node (node (lf 10000375941) (lf 1117012563684425818) (lf 10000375941) (lf 10000375941)) (node (lf 11879686309) (lf 101165136265224) (lf 11879686309) (lf 11879686309)) (node (lf 1728595) (lf 828759099465662500) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 11879456909) (lf 9150638997438796218412) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 107764488110088) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 1071984267011932264) (lf 53332690034775) (lf 53332690034775)) (lf 3260743)) (node (node (lf 6241394709) (lf 8634085135074296856634) (lf 6241394709) (lf 6241394709)) (node (lf 1581121) (lf 828752500785184780) (lf 1581121) (lf 1581121)) (lf 8121032807) (lf 3449251)) (node (node (lf 125905692565667) (lf 9150593986731289870426) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 7305658333195195957270) (lf 57730333745223) (lf 57730333745223)) (lf 2023543) (lf 1008908577555300359))) (node (node (node (lf 1138699) (lf 136348502524006) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 738678302235164680) (lf 11879702699) (lf 11879702699)) (node (lf 14497120404) (lf 972867685371740196) (lf 14497120404) (lf 14497120404)) (lf 3293473)) (node (node (lf 1220629) (lf 8043681236124437119030) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1044942872669356040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517664) (lf 3408215)) (node (node (lf 6375596055) (lf 8265123235300205346880) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7305703363693911605260) (lf 1597507) (lf 1597507)) (lf 109412288176133265261412394) (lf 123154362793995)) (node (node (lf 100067236438150) (lf 81372115009544) (lf 100067236438150) (lf 100067236438150)) (node (lf 128107668906181) (lf 6272640667264605274138) (lf 128107668906181) (lf 128107668906181)) (lf 136905708339416) (lf 105562176667712)))) (node (node (node (node (lf 548875) (lf 1008916276754251848) (lf 548875) (lf 548875)) (node (lf 129204227498147) (lf 792710503452475400) (lf 129204227498147) (lf 129204227498147)) (node (lf 1654980) (lf 747685504442744864) (lf 1654980) (lf 1654980)) (lf 3227907)) (node (node (lf 647199) (lf 8412580083304722071596) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 1044925280483049480) (lf 12953460909) (lf 12953460909)) (node (lf 1843417) (lf 7969885243834116915238) (lf 1843417) (lf 1843417)) (lf 3506485)) (node (node (lf 14563942549) (lf 8634103147273783115830) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276715) (lf 6124985642184786214924) (lf 105015911276715) (lf 105015911276715)) (lf 59930162520101) (lf 3391845)) (node (node (lf 15100813457) (lf 8412697192288196706376) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 828753600833699860) (lf 15369543875) (lf 15369543875)) (lf 1958123) (lf 864791193073483830))) (node (node (node (lf 1597587) (lf 9328967766) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 882786895388639240) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198023) (lf 972865486348484640) (lf 13893198023) (lf 13893198023)) (lf 3244301)) (node (node (lf 7600842271574581133446) (lf 8265123224305089069100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3422855189) (lf 891806189405683720) (lf 3422855189) (lf 3422855189)) (node (lf 104576584825607806998102042) (lf 1044931877553176624) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375425)) (node (node (lf 120409073868947) (lf 8633977048683239768122) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372703) (lf 6125012663782550487052) (lf 106115691372703) (lf 106115691372703)) (lf 57731273252903) (lf 3342703)) (node (node (lf 15235080355) (lf 1026943867054456918) (lf 15235080355) (lf 15235080355)) (node (lf 927851487757353094) (lf 972858889278717972) (lf 927851487757353094) (lf 927851487757353094)) (lf 1007667) (lf 1053942375476805643))) (node (node (node (lf 13221666949) (lf 123152148201483) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 972859988789870600) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 7969786163542802956324) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 1543675923) (lf 8264979114614571089974) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 118759604551688) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321423) (lf 8191246189211708604484) (lf 15101321423) (lf 15101321423)) (lf 3490121)) (node (node (lf 1279072873855795212) (lf 9150611983537613340730) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1441187619047604256) (lf 738667310071709708) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7047258185) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 1117012562409209946) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 7453250300183650320406) (lf 57729796874309) (lf 57729796874309)) (lf 7986798679) (lf 1026922978682372154))) (node (node (node (lf 614411) (lf 1117021359777448042) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 101165807435784) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 828759099599880230) (lf 52232775720983) (lf 52232775720983)) (lf 3195179)) (node (node (lf 1220741) (lf 8633977046484216512566) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 999907975236206600) (lf 12953526455) (lf 12953526455)) (lf 15101313240) (lf 3277145)) (node (node (lf 12819112095) (lf 9150566950839874437184) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 8191246158425383026700) (lf 5033746499) (lf 5033746499)) (lf 131407411962027) (lf 837764092583575563)) (node (node (lf 7046750245) (lf 747685507328426016) (lf 7046750245) (lf 7046750245)) (node (lf 127557845983430) (lf 7453250302382673575962) (lf 127557845983430) (lf 127557845983430)) (lf 1007707) (lf 1008911876090232843)))) (node (node (node (node (lf 1106053) (lf 109960223309896) (lf 1106053) (lf 1106053)) (node (lf 129205167022243) (lf 891789696731021320) (lf 129205167022243) (lf 129205167022243)) (node (lf 1605772) (lf 855785095008075808) (lf 1605772) (lf 1605772)) (lf 3326211)) (node (node (lf 1187975) (lf 900814489246040108) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 855775192826560520) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 1044926379995037734) (lf 136904298930377) (lf 136904298930377)) (lf 3424567)) (node (node (lf 118757994446996) (lf 9150639002936354357302) (lf 118757994446996) (lf 118757994446996)) (node (lf 855786745484361882) (lf 7010429357724455305228) (lf 855786745484361882) (lf 855786745484361882)) (lf 13134568226422340206628) (lf 3359079)) (node (node (lf 1335331) (lf 8412724213885960978504) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 7305703368091958116372) (lf 13490495621) (lf 13490495621)) (lf 1958063) (lf 100064618528822))) (node (node (node (lf 1409359877) (lf 1008926169741606923) (lf 1409359877) (lf 1409359877)) (node (lf 11068532857727317475340) (lf 972858889278226440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 7305658340891777351716) (lf 16040714439) (lf 16040714439)) (lf 3211535)) (node (node (lf 5435957261) (lf 8412724198492798189612) (lf 5435957261) (lf 5435957261)) (node (lf 20669825044) (lf 101166881308680) (lf 20669825044) (lf 20669825044)) (node (lf 122060489244874) (lf 1044942878038360132) (lf 122060489244874) (lf 122060489244874)) (lf 3506497)) (node (node (lf 981886983751221386) (lf 1026922976333447226) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911309487) (lf 7305604284502109274124) (lf 105015911309487) (lf 105015911309487)) (lf 108203214782563847118798918) (lf 3424627)) (node (node (lf 1351717) (lf 1053967664244621398) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 828750302432985110) (lf 1646665) (lf 1646665)) (lf 13651140118577370775602) (lf 864793392096739386))) (node (node (node (lf 188423) (lf 125353386098788) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 765696601867108360) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 891813892295540772) (lf 14698569875) (lf 14698569875)) (lf 3391773)) (node (node (lf 12013707411) (lf 864791189785149494) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 882809985133166600) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926708908190) (lf 972886377069412422) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667)) (node (node (lf 2214846491) (lf 8043681241621995257920) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 747674509326467084) (lf 106115691389105) (lf 106115691389105)) (lf 136904835899593) (lf 3416479)) (node (node (lf 1368103) (lf 9150612004428334268512) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 972859988790345750) (lf 57730333810761) (lf 57730333810761)) (lf 16712130743) (lf 1053944576446644282))) (node (node (node (lf 1663115) (lf 8264961094718503436332) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 909815090625380360) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 8560081975002093977638) (lf 47834326425623) (lf 47834326425623)) (lf 3326251)) (node (node (lf 10256777031044682629126) (lf 100062403936310) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 972888576092618760) (lf 1531963) (lf 1531963)) (lf 1859683) (lf 3440987)) (node (node (lf 14966579355) (lf 1026926275002662976) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 675621313334919188) (lf 15235326147) (lf 15235326147)) (lf 130857656139946) (lf 981879282806915083)) (node (node (lf 3288637449) (lf 891803993939427366) (lf 3288637449) (lf 3288637449)) (node (lf 12175328513094792527882) (lf 7305766421785276301338) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 893021) (lf 105562176798784)))) (node (node (node (node (lf 1597573) (lf 1117002667811340360) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 1044912086343319560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 101165807829024) (lf 6376005711) (lf 6376005711)) (lf 3383707)) (node (node (lf 1302667) (lf 900814490319781932) (lf 1302667) (lf 1302667)) (node (lf 417811) (lf 91264834125832) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 891813893100847152) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 1269787) (lf 8412580091001303466042) (lf 1269787) (lf 1269787)) (node (lf 12886425772) (lf 666609716033650700) (lf 12886425772) (lf 12886425772)) (lf 128108474425509) (lf 3539303)) (node (node (lf 3422871587) (lf 1026930673049174088) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 7305793440084505690132) (lf 15369543813) (lf 15369543813)) (lf 15973810352) (lf 1008906378532012043))) (node (node (node (lf 2483134469) (lf 119855827959898) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 720658405899026440) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 8560036937906308562980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326223)) (node (node (lf 3288604689) (lf 1026915279886385196) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 96762392346632) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 1071965575314260038) (lf 6510321755) (lf 6510321755)) (lf 3227973)) (node (node (lf 1812111373) (lf 8634058113476532584506) (lf 1812111373) (lf 1812111373)) (node (lf 12819325087) (lf 828750301761896460) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 3252619)) (node (node (lf 6778363941) (lf 1117021358502264918) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 828752501456273430) (lf 40136939708425) (lf 40136939708425)) (lf 1859795) (lf 102263641784378))) (node (node (node (lf 1368199) (lf 1117018060974129252) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 891797393312530440) (lf 7449468971) (lf 7449468971)) (node (lf 14497235140) (lf 1071957877390688292) (lf 14497235140) (lf 14497235140)) (lf 3522845)) (node (node (lf 14161207443) (lf 864791190858891318) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 891820483057057800) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332689952801) (lf 8560289158177139441734) (lf 53332689952801) (lf 53332689952801)) (lf 3293521)) (node (node (lf 2080595991) (lf 8633977051981774651456) (lf 2080595991) (lf 2080595991)) (node (lf 12953526433) (lf 7305676342096147333132) (lf 12953526433) (lf 12953526433)) (lf 59930565173323) (lf 3539325)) (node (node (lf 88859811120685952352403462) (lf 1053967664244637796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527523827993837576) (lf 7305631313796454940698) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 206716307161192) (lf 1116994970222805003))) (node (node (node (lf 11611021453) (lf 9150404810258172526636) (lf 11611021453) (lf 11611021453)) (node (lf 4362477615) (lf 1044923081459761160) (lf 4362477615) (lf 4362477615)) (node (lf 1777753) (lf 909828290939273254) (lf 1777753) (lf 1777753)) (lf 3457325)) (node (node (lf 12282224791) (lf 8412697182392592056374) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957843482) (lf 999917870841004040) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7181459523) (lf 3318163)) (node (node (lf 1318945) (lf 1116998268758048832) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 7453178241490100633620) (lf 14161633475) (lf 14161633475)) (lf 7315742765) (lf 1026915279751708683)) (node (node (lf 1333122667527847972) (lf 909820591472197674) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15772278987) (lf 6125057710773940551712) (lf 15772278987) (lf 15772278987)) (lf 16577716415) (lf 1116998268757737483))))) (node (node (node (node (node (lf 548869) (lf 981894678989979720) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 720652908340805640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 6494001599448057430048) (lf 129207314768067) (lf 129207314768067)) (lf 15973728446)) (node (node (lf 385035) (lf 8633913990591875072044) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 909817289648668680) (lf 11879702701) (lf 11879702701)) (node (lf 1549291054346977352) (lf 1071957877524906022) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3391797)) (node (node (lf 14563942551) (lf 8634085132875273601078) (lf 14563942551) (lf 14563942551)) (node (lf 12550824107) (lf 5682263784414951669772) (lf 12550824107) (lf 12550824107)) (lf 15772442787) (lf 3514795)) (node (node (lf 15100813471) (lf 1053952271081717832) (lf 15100813471) (lf 15100813471)) (node (lf 11953940559313576148996) (lf 720657309608706068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1648378493627121710) (lf 1116987274916986924))) (node (node (node (lf 1335435) (lf 125353386082390) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 747678904554258440) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 891800692518862880) (lf 6375989319) (lf 6375989319)) (lf 3326217)) (node (node (lf 1433759) (lf 94564845797420) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 792726996127137800) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 891809488611885104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309887)) (node (node (lf 102815008776339) (lf 8265042167208377647162) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 5682272791614206427148) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 127558718357668) (lf 3539307)) (node (node (lf 15235063971) (lf 1008926169741606998) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 8191246162823429537812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974931) (lf 100062403674123))) (node (node (node (lf 11074117765) (lf 1026943869403299936) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 882787994900283400) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 7305703376888051138596) (lf 6107619411) (lf 6107619411)) (lf 3293463)) (node (node (lf 11879587985) (lf 7084387493895012302902) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 108863999754248) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690001999) (lf 7969885257028256448574) (lf 53332690001999) (lf 53332690001999)) (lf 3293511)) (node (node (lf 6241394701) (lf 9150593969139103825978) (lf 6241394701) (lf 6241394701)) (node (lf 35738356162593) (lf 7010501415318493364236) (lf 35738356162593) (lf 35738356162593)) (lf 7047274569) (lf 3473785)) (node (node (lf 125905692565637) (lf 1026940568653824090) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 747680006884605974) (lf 48933166964745) (lf 48933166964745)) (lf 8121147495) (lf 1008908580172857402))) (node (node (node (lf 106507) (lf 136347495743499) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 747685501624123400) (lf 11879702695) (lf 11879702695)) (node (lf 48934106587207) (lf 1044925280483409956) (lf 48934106587207) (lf 48934106587207)) (lf 3227943)) (node (node (lf 172051) (lf 8265042165009354391606) (lf 172051) (lf 172051)) (node (lf 9076626847213796245654) (lf 909835981346619400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738600452128) (lf 3424599)) (node (node (lf 6375858207) (lf 8412697187890150195264) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 855785093665898508) (lf 4765294659) (lf 4765294659)) (lf 109412288167125515646877738) (lf 9060532235)) (node (node (lf 819750800901554310) (lf 82471626653704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296258756) (lf 828753601236353050) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 136905708339384) (lf 105558888153099)))) (node (node (node (node (lf 286739) (lf 1008916277022687304) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 101164465094664) (lf 129205167038635) (lf 129205167038635)) (node (lf 13557596300) (lf 7305676353091263610912) (lf 13557596300) (lf 13557596300)) (lf 3260675)) (node (node (lf 647215) (lf 864785693300752428) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 765703198936973320) (lf 11879686289) (lf 11879686289)) (node (lf 16711885001) (lf 8191246172719034187814) (lf 16711885001) (lf 16711885001)) (lf 3522869)) (node (node (lf 14564139157) (lf 9150611981338590085174) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276699) (lf 6272559594774731063308) (lf 105015911276699) (lf 105015911276699)) (lf 59930430971973) (lf 3424613)) (node (node (lf 15101075617) (lf 981894676775387208) (lf 15101075617) (lf 15101075617)) (node (lf 15369543875) (lf 7305658332095684329492) (lf 15369543875) (lf 15369543875)) (lf 16040943823) (lf 864791188308672523))) (node (node (node (lf 1597603) (lf 136348502523990) (lf 1597603) (lf 1597603)) (node (lf 11068262641749675245580) (lf 891794094777597960) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 1044923081460154400) (lf 14966972619) (lf 14966972619)) (lf 3293453)) (node (node (lf 1187857) (lf 8412697176895033917484) (lf 1187857) (lf 1187857)) (node (lf 20669939748) (lf 909820588183601160) (lf 20669939748) (lf 20669939748)) (node (lf 122610245066955) (lf 909831590682116158) (lf 122610245066955) (lf 122610245066955)) (lf 3408193)) (node (node (lf 837756402512576650) (lf 9150485882748046737466) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575607) (lf 6272586616372495335436) (lf 12953575607) (lf 12953575607)) (lf 61029808365639) (lf 3482023)) (node (node (lf 12013887651) (lf 123152148201558) (lf 12013887651) (lf 12013887651)) (node (lf 109964519030918) (lf 1044916484390387732) (lf 109964519030918) (lf 109964519030918)) (lf 811091) (lf 1053942377691824182))) (node (node (node (lf 13221798021) (lf 1053965465221333003) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1044917583901540360) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 8560081973902582349860) (lf 1728707) (lf 1728707)) (lf 3277083)) (node (node (lf 1812127763) (lf 8412553067204515938358) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 122058139484168) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321375) (lf 8560181070686570725444) (lf 15101321375) (lf 15101321375)) (lf 3162443)) (node (node (lf 1279072873453092876) (lf 1116994970223165498) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 175926222913568) (lf 8781388846397831544844) (lf 175926222913568) (lf 175926222913568)) (lf 8121032777) (lf 3219847)) (node (node (lf 125355399856260) (lf 9150639022727563657306) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 1071957876451164182) (lf 44535120437257) (lf 44535120437257)) (lf 7986798647) (lf 1026922976333217803))) (node (node (node (lf 1155211) (lf 7084369473998944649260) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 855771894291628040) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 7305703377987562766374) (lf 48934106488855) (lf 48934106488855)) (lf 3244331)) (node (node (lf 1237015) (lf 9150485880549023481910) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1044943972181000200) (lf 16711622839) (lf 16711622839)) (lf 123709958062240) (lf 3342681)) (node (node (lf 14966595743) (lf 8412724209487914467392) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 972854491232206860) (lf 13356277955) (lf 13356277955)) (lf 131407411765419) (lf 864785695515344940)) (node (node (lf 3288653833) (lf 747687706351681572) (lf 3288653833) (lf 3288653833)) (node (lf 127557845983428) (lf 855785094605422618) (lf 127557845983428) (lf 127557845983428)) (lf 1007675) (lf 1026926277217255488)))) (node (node (node (node (lf 1138821) (lf 109960491745352) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 76971182751752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 882806692772347936) (lf 1695823) (lf 1695823)) (lf 3350935)) (node (node (lf 1302673) (lf 8043681230626878980140) (lf 1302673) (lf 1302673)) (node (lf 450611) (lf 882796790993436680) (lf 450611) (lf 450611)) (node (lf 15101272265) (lf 828759099868315690) (lf 15101272265) (lf 15101272265)) (lf 3522871)) (node (node (lf 118759605059732) (lf 7379562422871689527354) (lf 118759605059732) (lf 118759605059732)) (node (lf 1581243) (lf 7231790286609372577804) (lf 1581243) (lf 1581243)) (lf 13134550210374361710628) (lf 3408231)) (node (node (lf 2617548835) (lf 1008916274539659336) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 792714903646765076) (lf 15369576645) (lf 15369576645)) (lf 16040943823) (lf 981884783385329718))) (node (node (node (lf 2483101701) (lf 1026940570868416602) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786243596) (lf 1044916484389896200) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 7453232293481722200100) (lf 16040845519) (lf 16040845519)) (lf 3244303)) (node (node (lf 2214731785) (lf 1008900881376870444) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 882802288551657480) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 108863999836230) (lf 122060489244826) (lf 122060489244826)) (lf 3522881)) (node (node (lf 8043618172539877081226) (lf 102261427191866) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 693631313797922828) (lf 105015911309471) (lf 105015911309471)) (lf 108203214782563847118798886) (lf 3473779)) (node (node (lf 303139) (lf 1117018059967332438) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 7305631311597431685142) (lf 44535120453701) (lf 44535120453701)) (lf 2023651) (lf 864793387331960843))) (node (node (node (lf 319495) (lf 125351171489803) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 792718200033984520) (lf 7449485359) (lf 7449485359)) (node (lf 14564352197) (lf 909828290805055524) (lf 14564352197) (lf 14564352197)) (lf 3440925)) (node (node (lf 14161191059) (lf 8043645207327418089526) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 891817184522125320) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 1044943972181082182) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 2214846487) (lf 8265042170506912530496) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 6494019602851450667020) (lf 106115691389089) (lf 106115691389089)) (lf 16712016073) (lf 3441021)) (node (node (lf 6912598055) (lf 1053965465221382240) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852041) (lf 1044917583902015510) (lf 48933703852041) (lf 48933703852041)) (lf 2023607) (lf 1053944574500093963))) (node (node (node (lf 1155085) (lf 8412535047308448284716) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 87966299193352) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 855785095410728998) (lf 52232641372183) (lf 52232641372183)) (lf 3375405)) (node (node (lf 10256777044239291965446) (lf 1053942375477067830) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 118753162035208) (lf 34638576050203) (lf 34638576050203)) (lf 6913040483) (lf 3473755)) (node (node (lf 12819095703) (lf 8634103152771341254720) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 6051225691885624573972) (lf 13624729795) (lf 13624729795)) (lf 130857655943338) (lf 1008900880973791239)) (node (node (lf 7046832165) (lf 91267720151078) (lf 7046832165) (lf 7046832165)) (node (lf 12175328519692063694858) (lf 7969849208440028119066) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 208915397443676) (lf 105559961894923)))) (node (node (node (node (lf 1204359) (lf 1117002668079775816) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1071933684510195720) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1044936279357980704) (lf 7449747535) (lf 7449747535)) (lf 3178761)) (node (node (lf 1433739) (lf 8633977040986658373676) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 972868784883023880) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 909828291610361904) (lf 51133398212635) (lf 51133398212635)) (lf 3473723)) (node (node (lf 3959676955) (lf 8633941019886220738618) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 7969660049559096819724) (lf 1564735) (lf 1564735)) (lf 128108474179749) (lf 3359083)) (node (node (lf 6644097059) (lf 8634103157169387765832) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 882786896194338836) (lf 15369543813) (lf 15369543813)) (lf 1949872) (lf 1026920779659116598))) (node (node (node (lf 4630618117) (lf 119853613269003) (lf 4630618117) (lf 4630618117)) (node (lf 11611234469) (lf 738672804676943880) (lf 11611234469) (lf 11611234469)) (node (lf 1513254010252492816) (lf 8781397866791225835556) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3162391)) (node (node (lf 5436088337) (lf 8634103141776224976940) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161703) (lf 972874282441244680) (lf 65425170161703) (lf 65425170161703)) (node (lf 761947) (lf 118759604551760) (lf 761947) (lf 761947)) (lf 3342661)) (node (node (lf 6241345557) (lf 9150566947541339553850) (lf 6241345557) (lf 6241345557)) (node (lf 12819292335) (lf 7305631306099873546252) (lf 12819292335) (lf 12819292335)) (lf 57731273498697) (lf 3375481)) (node (node (lf 827429) (lf 8412724223781565628506) (lf 827429) (lf 827429)) (node (lf 48933703852103) (lf 738672807629848598) (lf 48933703852103) (lf 48933703852103)) (lf 1859763) (lf 102260353220619))) (node (node (node (lf 1630343) (lf 1117018059967332363) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 84667764260872) (lf 4228243495) (lf 4228243495)) (node (lf 14497235092) (lf 891802891542118436) (lf 14497235092) (lf 14497235092)) (lf 3178785)) (node (node (lf 12013756563) (lf 8633941017687197483062) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 107757508788232) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332555735073) (lf 1044953867785797712) (lf 53332555735073) (lf 53332555735073)) (lf 3342673)) (node (node (lf 4228112411) (lf 1008911876090413120) (lf 4228112411) (lf 4228112411)) (node (lf 12953460897) (lf 7453250294686092181516) (lf 12953460897) (lf 12953460897)) (lf 61030076604459) (lf 3383707)) (node (node (lf 819750800901554310) (lf 1117018059967348836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 720660608143589402) (lf 119310502125765) (lf 119310502125765)) (lf 206716307161176) (lf 1116994971498381370))) (node (node (node (lf 774698310208405636) (lf 7379535393577343860780) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477613) (lf 747687700647411720) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348809) (lf 101166210482214) (lf 53332287348809) (lf 53332287348809)) (lf 3506477)) (node (node (lf 819742003734659206) (lf 8634058111277509328950) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 1044953867785797640) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15772459235) (lf 3375457)) (node (node (lf 4362346527) (lf 9150639008433912496192) (lf 4362346527) (lf 4362346527)) (node (lf 15235375299) (lf 693635711844433940) (lf 15235375299) (lf 15235375299)) (lf 7315693613) (lf 94564845453323)) (node (node (lf 1333122666856742920) (lf 972886379418288198) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14698504387) (lf 6493992592248802672672) (lf 14698504387) (lf 14698504387)) (lf 16040845503) (lf 1116998270033264704))))) (node (node (node (node (node (lf 155659) (lf 981894675969933323) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 747674506507681800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 828753601639006240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3187075)) (node (node (lf 647179) (lf 864785692227010604) (lf 647179) (lf 647179)) (node (lf 12953460911) (lf 90165322481672) (lf 12953460911) (lf 12953460911)) (node (lf 15101272265) (lf 882796791798988838) (lf 15101272265) (lf 15101272265)) (lf 3424565)) (node (node (lf 14564139159) (lf 9150593966940080570422) (lf 14564139159) (lf 14564139159)) (node (lf 12550824091) (lf 5903624713299868942348) (lf 12550824091) (lf 12550824091)) (lf 1053967672365564066) (lf 3539297)) (node (node (lf 123708011454623) (lf 1117002666804428872) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495683) (lf 828752501322055700) (lf 13490495683) (lf 13490495683)) (lf 1648378493358686254) (lf 837769595309211702))) (node (node (node (lf 1597579) (lf 9060532310) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 792714901499052040) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 7969885240535582031904) (lf 7449731143) (lf 7449731143)) (lf 3178765)) (node (node (lf 1695903) (lf 1053936877918928940) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 101166478606344) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 7969885249331675054128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326271)) (node (node (lf 120407194820755) (lf 8412616119798322495546) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732412989545260630046) (lf 6272568601973985820684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 57731273482311) (lf 3285391)) (node (node (lf 11476983971) (lf 1026940568519524438) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8560181044298291658772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974899) (lf 1053942375476805639))) (node (node (node (lf 13221601413) (lf 1026943867054456843) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 891795194289242120) (lf 11879686285) (lf 11879686285)) (node (lf 5839151171) (lf 7453277329477995986980) (lf 5839151171) (lf 5839151171)) (lf 3326231)) (node (node (lf 96767761850508) (lf 7379535399074901999670) (lf 96767761850508) (lf 96767761850508)) (node (lf 101717107957927) (lf 111063023042568) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001951) (lf 891820483728162884) (lf 53332690001951) (lf 53332690001951)) (lf 3342663)) (node (node (lf 1279039888104259596) (lf 1026922976467779642) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 175926223028272) (lf 7305649320498383061004) (lf 175926223028272) (lf 175926223028272)) (lf 66527500738633) (lf 3506553)) (node (node (lf 94569074278532) (lf 8634103167064992415834) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 8191102048734865047574) (lf 57729259986953) (lf 57729259986953)) (lf 8121147479) (lf 1008908577555300363))) (node (node (node (lf 221195) (lf 136348770959462) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 765699900402040840) (lf 12819243183) (lf 12819243183)) (node (lf 48934106587159) (lf 8781695104366632828964) (lf 48934106587159) (lf 48934106587159)) (lf 3260711)) (node (node (lf 172037) (lf 8412616117599299239990) (lf 172037) (lf 172037)) (node (lf 9076653869361651826838) (lf 108857020432392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12986944727638820388896) (lf 3490135)) (node (node (lf 10805829787) (lf 981890278728876096) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1044936278015803404) (lf 5033730115) (lf 5033730115)) (lf 109412288176132714901618730) (lf 819749699241558060)) (node (node (lf 3288653861) (lf 108859906113544) (lf 3288653861) (lf 3288653861)) (node (lf 118760746303684) (lf 6494019610548032061466) (lf 118760746303684) (lf 118760746303684)) (lf 136905708208312) (lf 981890280943468608)))) (node (node (node (node (lf 548883) (lf 1026930675263766600) (lf 548883) (lf 548883)) (node (lf 129204361715875) (lf 855760899175186440) (lf 129204361715875) (lf 129204361715875)) (node (lf 1654924) (lf 7453250305681208459296) (lf 1654924) (lf 1654924)) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 8633941012189639344172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 792724797103849480) (lf 12953460881) (lf 12953460881)) (node (lf 1777865) (lf 8560181054193896308774) (lf 1777865) (lf 1777865)) (lf 3359031)) (node (node (lf 14564139169) (lf 1053942375477198902) (lf 14564139169) (lf 14564139169)) (node (lf 105015911211163) (lf 6493920523659648335884) (lf 105015911211163) (lf 105015911211163)) (lf 59930162274341) (lf 3457381)) (node (node (lf 123708011454609) (lf 8634058121173113978952) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646789) (lf 747678907372978196) (lf 1646789) (lf 1646789)) (lf 16040943791) (lf 900819990092513334))) (node (node (node (lf 7158066364012550996100) (lf 136347495612427) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 909808493555515400) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 6494001601647080685604) (lf 16040714443) (lf 16040714443)) (lf 3326221)) (node (node (lf 1140957193) (lf 8634058105779951190060) (lf 1140957193) (lf 1140957193)) (node (lf 20669939732) (lf 93463857414152) (lf 20669939732) (lf 20669939732)) (node (lf 122610245066907) (lf 891820490707484740) (lf 122610245066907) (lf 122610245066907)) (lf 3440961)) (node (node (lf 981871590588432522) (lf 981886979388653626) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575599) (lf 828747003226963980) (lf 12953575599) (lf 12953575599)) (lf 56631493189671) (lf 3359091)) (node (node (lf 15235113123) (lf 1053965465221333078) (lf 15235113123) (lf 15235113123)) (node (lf 113263121064070) (lf 1071938082557263892) (lf 113263121064070) (lf 113263121064070)) (lf 811059) (lf 1116992772206690358))) (node (node (node (lf 1105927) (lf 1117015861950873696) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 720660604922314760) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 855785095276511268) (lf 1728659) (lf 1728659)) (lf 3326235)) (node (node (lf 10134659219) (lf 8633913996089433210934) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 127555697704968) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967070927) (lf 972885277557784644) (lf 14967070927) (lf 14967070927)) (lf 3195211)) (node (node (lf 1279072873855746060) (lf 9150639005135377612858) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12953575609) (lf 828753600296828940) (lf 12953575609) (lf 12953575609)) (lf 16712016101) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 1026943867188707424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 882787995705966614) (lf 48933166948361) (lf 48933166948361)) (lf 7986667575) (lf 102263641915450))) (node (node (node (lf 1269899) (lf 7379517379178834346028) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 882793492458504200) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 792724799251415078) (lf 52232641470535) (lf 52232641470535)) (lf 3260715)) (node (node (lf 47832447049751) (lf 1008906378532274230) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 1071965570347876360) (lf 16711688377) (lf 16711688377)) (lf 15101313184) (lf 3359067)) (node (node (lf 10671579287) (lf 1008911876493148224) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1044912086343876620) (lf 13624713411) (lf 13624713411)) (lf 129207851638955) (lf 864785690750451723)) (node (node (lf 7046832167) (lf 101166210834470) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 909828290133966874) (lf 1663051) (lf 1663051)) (lf 1007725) (lf 1026926274868150283)))) (node (node (node (node (lf 1204357) (lf 1053952273028038728) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 972854491231649800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 891813892027105312) (lf 5436465227) (lf 5436465227)) (lf 3449251)) (node (node (lf 1433745) (lf 8265042159511796252716) (lf 1433745) (lf 1433745)) (node (lf 483379) (lf 891803990382395400) (lf 483379) (lf 483379)) (node (lf 16711950553) (lf 7453376411968333201450) (lf 16711950553) (lf 16711950553)) (lf 3359035)) (node (node (lf 118759605141654) (lf 8043645209526441345082) (lf 118759605141654) (lf 118759605141654)) (node (lf 1532077) (lf 7305577262904345001996) (lf 1532077) (lf 1532077)) (lf 13134568224772871192612) (lf 3424615)) (node (node (lf 2885984291) (lf 8634085142770878251080) (lf 2885984291) (lf 2885984291)) (node (lf 1876165) (lf 891813891221798932) (lf 1876165) (lf 1876165)) (lf 16040927409) (lf 981884780365135883))) (node (node (node (lf 4630585349) (lf 1026940568519524363) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1071938082556772360) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 747687703466000420) (lf 53331750412361) (lf 53331750412361)) (lf 3260687)) (node (node (lf 3288473609) (lf 8634085127377715462188) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 891809487940616200) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060489179290) (lf 972886383511928902) (lf 122060489179290) (lf 122060489179290)) (lf 3547567)) (node (node (lf 2214813717) (lf 8265123232001670463546) (lf 2214813717) (lf 2214813717)) (node (lf 12819325111) (lf 6051252709085342334988) (lf 12819325111) (lf 12819325111)) (lf 108203214755541699262988326) (lf 3506547)) (node (node (lf 6778298403) (lf 128649974825046) (lf 6778298403) (lf 6778298403)) (node (lf 48933166964805) (lf 6125057705276382412822) (lf 48933166964805) (lf 48933166964805)) (lf 2023635) (lf 900822189115768890))) (node (node (node (lf 581639) (lf 1053967664244621323) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 101165404733448) (lf 3154468903) (lf 3154468903)) (node (lf 14161584277) (lf 101166076264484) (lf 14161584277) (lf 14161584277)) (lf 3473693)) (node (node (lf 10403111059) (lf 8265006136212335362102) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 972881979022753800) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018385) (lf 8191327255104513048646) (lf 53332690018385) (lf 53332690018385)) (lf 3211601)) (node (node (lf 4228128799) (lf 8412616123096857378880) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 828755799320117260) (lf 106115691323553) (lf 106115691323553)) (lf 136355080077512) (lf 3473789)) (node (node (lf 6912663591) (lf 1117015860944093280) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 6051252716781923729434) (lf 57729796874249) (lf 57729796874249)) (lf 2039929) (lf 1053944576715079738))) (node (node (node (lf 9887652990688889487364) (lf 819749697026965548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 972865486348091400) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 882806693175001126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391789)) (node (node (lf 84023517546408279781031942) (lf 1116992771199778870) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909034) (lf 122052099571720) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7181475939) (lf 3490139)) (node (node (lf 14966579351) (lf 9150611986836148224064) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 828747003763834900) (lf 14161600707) (lf 14161600707)) (lf 129207784521898) (lf 1008900883591462956)) (node (node (lf 7046733833) (lf 972868787232243750) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 8191246166121964421146) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577847519) (lf 1053947873035026443)))) (node (node (node (node (lf 1335431) (lf 119855827861590) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 675621309442588680) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7305766425083811184672) (lf 5302214727) (lf 5302214727)) (lf 3211529)) (node (node (lf 1302663) (lf 9150485875051465343020) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 999890383049900040) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 1044936280431722544) (lf 52232909840411) (lf 52232909840411)) (lf 3506491)) (node (node (lf 6107160603) (lf 9150449853951027707962) (lf 6107160603) (lf 6107160603)) (node (lf 35738356244535) (lf 8191020978444014092300) (lf 35738356244535) (lf 35738356244535)) (lf 127558718603460) (lf 3391851)) (node (node (lf 11208532131) (lf 9150611991234194735176) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 7453376399873705295892) (lf 47834058006599) (lf 47834058006599)) (lf 1900720) (lf 1026920777309929483))) (node (node (node (lf 2483200005) (lf 1117012563415990362) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 747680004065902600) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256791076880) (lf 828755800930730020) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3211543)) (node (node (lf 5436219409) (lf 9150611975841031946284) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 1044931877552914440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794717) (lf 127555697705040) (lf 794717) (lf 794717)) (lf 3162439)) (node (node (lf 6241345549) (lf 8412724206189379584058) (lf 6241345549) (lf 6241345549)) (node (lf 12819292319) (lf 720652911562194956) (lf 12819292319) (lf 12819292319)) (lf 7047274597) (lf 3408249)) (node (node (lf 6778363941) (lf 1008926170144309338) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874311) (lf 6494001593950499291158) (lf 57729796874311) (lf 57729796874311)) (lf 1728691) (lf 981886982408585274))) (node (node (node (lf 4899086345) (lf 1117018061242564708) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 972862187813158920) (lf 7449468967) (lf 7449468967)) (node (lf 118761350267028) (lf 7969885242734605287460) (lf 118761350267028) (lf 118761350267028)) (lf 3244321)) (node (node (lf 14161240211) (lf 9150449851752004452406) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 972885277557686280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287299617) (lf 3277139)) (node (node (lf 6375596059) (lf 1026926274868330560) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 765688907835981836) (lf 106115288670369) (lf 106115288670369)) (lf 109412288176133265261609034) (lf 100064618266635)) (node (node (lf 95668720124038) (lf 9150639028225121796196) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595147973) (lf 828752501724708890) (lf 128106595147973) (lf 128106595147973)) (lf 206716307046488) (lf 900825487650652224))) (node (node (node (lf 139275) (lf 8043618180232095678508) (lf 139275) (lf 139275)) (node (lf 3288702993) (lf 792723697592205320) (lf 3288702993) (lf 3288702993)) (node (lf 66526963769431) (lf 972878685722574886) (lf 66526963769431) (lf 66526963769431)) (lf 3522861)) (node (node (lf 10805764245) (lf 9150566945342316298294) (lf 10805764245) (lf 10805764245)) (node (lf 12819325107) (lf 1071975465952673800) (lf 12819325107) (lf 12819325107)) (lf 15369789635) (lf 3408225)) (node (node (lf 6510092321) (lf 1008916274136924232) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 6051252713483388846100) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 1053936877918584843)) (node (node (lf 1333122667527831560) (lf 666609712007053320) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15772246211) (lf 828752502127362080) (lf 15772246211) (lf 15772246211)) (lf 16510730462) (lf 109960223178824))))))
set_option maxRecDepth 524288 in
private def p24877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5a372c7430dc91a4e3a186928e1b1d0c38647058ea61ce233bc7530ced194e3a986528c171cec30546cd8e9636f235bc74b0d991ad635b86b48d431adc350468d8d6e1a3233fc6b70cfd196e35b865a8e071c1438146f78e0a1bda373c7050dcd1b2e38286ca8cb31c1432c47238e5a1c8a38cc72d0e311b2639686c88e1f1cb438746138eba184a38ec75d0e391c4e3ae87128d531aa439546ed8d521bb236ec6a90db91af635486bc8df71bec39444498e4e1122375c7270dd5198639386608c131d3430446b98e9a1ae22fac75b0be91d463ac85f48e731d442fa47378eae17d239ac7550be916ce39c85b28e5f1cdc2d946df8e6a16ca309c72f0b65112636f84488023184c008460d8c1a0042305c60b0021182630480109aef03340298d769b5f17ac6d74d2380e2348a68fc0711a3d34860388d2083cb016c0f241e180b607820efc05b03bd078e02d81e2843701c410d421580e2085210bc071042d0866038821899e701c467940fd80b203f203ec06d00f933b60378cec825f01bc097412d80de04b2099c06f02650eb602e83ac875f01741d74d0986ea3422671c05b19c537ce281802e9be308cc6d8c6890cf71cb433d46418cda1cec320815d00aa0aec6d84def8daa10fa1d8c05d076137b62c586048d4b1bec35246d38d521b4a6f5c4df087519ae0b480aa81f303e407044a18cd6082224ec4a1093a33d231bc4d50301023e31b808e9bd312542784d859b0a01da6f3c0691b25379615d860e9bc735d430e461580a201ac30a8dc89bc301b4039840e9b870dac6e14ddf8daa1102367c74d0d9d377603882630155376e14680aa8d833624207468180a2376a31ac08f0d0203ca318c08f0c6218d43a5873b0c3a1b046edc061000a0e92203c073080d376602d82650155375e1e6843a9bab05740338dd49b8f01446e34dd5819a0aec6c94dd3878210f26e8c03100ed373e29885868c73023c31c86fb0e52161a6e6c2650b39372620b805106d637226e5c0511b930f041d34607811e181c3184dc7800a018231dc63b011d371602880f29b8715741fb4dc189b633da35fc6070d7d36fe31086d89b7b18c404747318ea61cc42d946a38e4e1a8a6b7c08f1ade06026ddc21d052135ce008808f1ae61822338c6fb0ce11aee39d86ba8d8f1aa43634d859b0a023a6dcc1a1038d18ce319808e99ef023c2208cf70c6136de13485989b6b030c1484db38c4218aa6d8c0cd01e1081617a82049b5f12ec22284c30949077602d81dc9b5b01a41024dab84fa0d3234cc7530d3136a623d84ec9b4f1b74354862e9b1301b406182451b1136963a086ae9b47176c6d0c5f50e7e1d4c3a84d9f8d1219a6396866883bb09940ee46f19a32138a34bc7530de1186e30d86968e831d0c3a04d9d8c72023a6cdc297055d366614b82ac9b2f14ec6784d95818219326b6c095013635b26c8c2971b2119ae0478d730cd5199639d86648c431cec3104d9380a6023c34080f69b230ab46a082f89b1f1d7434b4d8d855a362e6ac85da8c531d343144cf58b6617d467a872e9b13011403e4d878e9a19aa6c2c6310e96189a30ac6c7011e185431d4d838c6a023a6c0c73b0d8135fe066860e9afb1a04047460f8c1e023a6bdc73b0c811a06320873b0c69183e30786368c2318443404d79808a071a326c06d1ad918f63a5863c8c871c9c326460f8c1e190c0784d7782b603c2324c74d0c9135d63a586be9ae71d343194d6f9ade1972098c06f026135c604a82908ccf190c39386669a0f18f43a5861c8e3f01cc68341d18ea61c7a0e4c1c9003207426b7c74b0c6135b6021807c83bb067c0ee4d6b80ba0db41d64d69803600b40e3474f8e9e17d209ac06f02691a561c7845a8c33186434a4d419a821a5a6b3c1a9035617026b2c5d11ac712446b0c2ef0bcd357e2e285410bb1357609081489ab7038c0894d598e7e1a163a986848c2f1d0430b86af068d355e2ce8d5584ee0d1a303c6070daa10f26a9c5cb074211da6a8c5d31a9f0bb42f34d4d834a00ba30dc61b0d560d226a5c6ab0d1f1d743474d49893234c26a3c5550b3135160bf83489a8711fc45146878d0e0d2430b86ae9a831d743414d3f855e342e2fa8d0b0d0d34f614a8d3b83ae0afa399c7330b651bbe377875d0ca134e62e886009a6f1bdc382869e9a6b1d743774d33818a0a42698c5550bc534be25285b30de61d0c39946e18eba1b82696cd250b8134ae32a8d298e861a1a693c28f050e02aa692c0290056141a691c1af04de085a690c26d0429347e13582169a3b0e5c2054d1b8802102a68cc7410e861c0268bc4311a013456039842b06ea101a1e1c3c315ea0efc57443c387a62be41e18ae69a27025404c84d29a2310c40bb84d287a70f4c1de8aec875701741d54d0f8e4e190a686c5f50e1a342e3a18754834b068c0d285c09a13017421583aa9a0f10b42034d058b32167c1348d03886a02aa680c16d09a533fe049809f0321247e4488317123d33f62e885e699f702940c84cf988761afc67bc74b0da933d63ae874e99e7069c10a4cf18bb6144c677c73f0e171d4c3854ced81be04ba675c5c90bb933a6226844f005d339e2d382ac99cb17b414e831f05ed338e0d3826b03c9338625d85eb09861114251495599c211fc240895499c32544241895c99bf337c470848311dd337e23f848111c9) (q (ReplayFast.packedGroup 6 0x2d965b2813918253ac613581a703bd3abe1328eaa8b5b168c2d6847684571a14382822b05653ab60d681af0b811bfe670847f09861a5c37f84e29d57067c0ef4dd586da3752754c0c506be0a42753c53107513a960668634884301ac21086cc9d4707e46414ea189b2137c57b4e9f82e20c3c0964e9d818a05ac0554e9b818a05b40554e9988660eba74bc263046e3a560d082149d2705ac133835706813a4667785da9d1f13dc28b4e8d9b4233aa6f1cde307493a2e36980109d13099c1a04e8784ce0a426dfcdbf08793a1638187509d0715742c24e8181960334582463580a618d273fc51d039939f6026802e9afb05bc06b80fc81eb05546be80f49cf705c4187826d068139e61878d209cef34a43574e7589ea144a739c7130e1139c62e9854f0bc939be068812c9cdb16ec28f4e6b88961a52734c44b08b5399e38687209ccb178c2da85209cc712ec2714e418896117271bc5791c8d376e22584609ba7154428f4da988960e5c2304861818a13ac0b68d0490ab1cdc39185648ceb1c7433a484b872e148a41ec69b1a52366a414c4c109691fd627e85708fa3100425947a58afe16623bec73f0bb90ca628084ff005d0bee22584b284631df44308329109608c441e84c91c821be4350806700d2374c71b84b50c0a0c7417d87f48efb0ca44258231107a132472086f90d42019c0348dd31bda162c25a831d0bfe0bec2da87d1061e15ca118cda90652212c3d288290996133472086f50cf61d94031806500d216642ce827710aa2194118877c90cb0a146ed48558eca018c72086f30e82398c432854f1a722154133857d01560a343be4e638a72171c2ed47a58f4a36a62c58e3710c11e9672086f90cb61bcc3a083291096019c03285ff0baa17443d28865097a052c675817b1b5138de72086f50e461be4350806700d601a42bf8e370ace15ec2d7877d05fa0c5c3e84dd39c821bd439186f90d42019c03485b70c0617fc18e858b1c6e0bec430857b1ba61f42730c16b031602aa72fc593015539762e385dd1cb736941a44e418652212c7208e59891613aa729c67b0d393906033806b0982132441e8829088a12aa71ec7230e6d1fd618187d08ac70c741a44329865217cc71e806700d2394c3e8856310aa15e42be88610efa162c300831d05f61a7c32c8e4106321fd22b1ce530fa20ca42f9806700d2158c3be83190fea0a5c72082fd1b1e19422b1c3290be638f4033806b00d215ec43084fd0b1615c42ff85630c01394e1948e3d1ca6215418b877d0af6218427e858b0ae60c043004e53865215f46e9c3170ef9195e10685728ac7130418e840105f620f434f86f7094d0ca625f865710c217a471e806b00d217d43a7865b0d421c742b1857f0c020ca472187f48caf374c3fa8e530fa201940348e43062e195c3be867b037208ca72bc4fd0a41394e2f6806700d2394a72ac5ed1ca71d3c14b8d8f05f939466d085d88653019c034831d05f60ca43e84dd39c7a374c3e883291c99393e145859c9ba717b471e806700d2374c17d831d1c9b162c3004e4b852e0bf2724c1a1042d391e03580691c7139166d085dc9c7b20a42e8886508fe17543d28e3d0fea33ac39f86531c8712fc720c06700ca38fe0bf814a9c7b20a42e8886508fe17542e18e3c9c7736bc71d86f29c7b1e9471e83150fa138f60338069053a0bf434d8e3b8e82177271bc06b00d215fc2c58e369c7313dc2b24e378ac6218271ac06d018202aa719c017038d38c61b683dd07551b7e29a87190dbd38be17a83269c5b101c1b784129c5701240e64e29806e0eec1d38de39bc60182713c06f099613240558e25803a04ba711c16f01ae04b2710c4af19d9387e0b082bb01e100f6059803d00ed37ce2828df29c3b126c2694e1b80560ec21bcc5d50bfd0dde1bc83770b811286034825905ea128270cc5910bfd385e13380c506ae0a4270ac41b0d99384e1ea80611c23189436e84409c1f352c1a34e0d8b2a17fa705c4fd0a3d38260ba826706a60b341a04e078b1615d2335c0590cd518b6338862d0e59381620e86cc9c0705e41a04d0382f2340a700c58d015537fe06780fc9bfb10c41d84d0384ea340a6fdc431075d37e627e85769bef0db46fac4310755375e14b82f69bab0f7c1d54dd39b1e1d3a6e8c47501ed372e37d85848ebb1d741a04dc586da0ec26e1c01f038d36f60d281ce9b230db41d54755816e0f543aa4d858c261a0a3aec2750bfd1d6e21980aa8eb30114060824900f91b9e373872e86e717d435a834886e30dcc1b885c08eaf057c3664755883a10f2173c68f0d050b7e16f85b905cd1d4e0328d848e9b02fc6e94615883e1852102c06904091d2e05c8dd68e8701ac6e1473b84ba37521e1c53907851ce60aa8dc48e6710646e5472d80ca3742395c5ed1b211ca602481c687a70f541e9406180a201822b3c5e90acd158e2f485628acb17a42b245618bd215822afc5e90abd12ae2f584aa894f17ac25344a38bd6128a03bc06500ed081e03482068247019c09143a780ae0e9a1f9c06b07e50e9602b83a48753015c1d441db80aa076a07bc05301ed03ce02980f281eb014c07a40f180a603c21f8c06b07e10fd603583f4841301a410443f780d60fda17bc5ed05ed12a62f584a8894b17ac25242fd8bda0bf217dc5ed05f50be62f682f88e4f1d0c39947178e86) (ReplayFast.packedGroup 6 0x322c61384dd0dc61d844f38cc5069e05fc3f146e380ba016c0868c8b13fa33240718ad90dc61cfc2ef8ae1055e1a342fa839710b605fc2be87f906321e02570c5b10b4e11da56cc0e30d0a07a41594ab1880215c2526c2470521279e15d825d01e907661e981d90573120c23e882c83b308ac02e8aeb149a016c54b89e700b2291c21b84390146027c0278ae9021a043c5168a710196055456c84d30936112c2308ab10c1e360c319863b05720aec36786a915aa17f457785850b0e13e40ec86e7088e182c1f8803915ca10245094ab180b601745588a9695b3017402c8a4702aa032c02d8a970c6a2ac612f825d15de17f456a4a4d80ba01ac0338ae514b612c450647658896134a115c3c1077e10dc21c822b16022b3c1df805b07822a8452683bd15fa04340878a3514f6032c0aa876515b229b62fe85988ecb013c15d825d0c1e3cf41d0876484570ed41e083bd0146027c1158adf15862b84269844b021a1182533c36b07e129860ad8ea4941b027c71247a3813e007409684b884570f041de843708720f4c05180a1013e016c02c801f04562bec5258a9d1596134c7208a610f463c747378a5f00ce056c31c858b0bfa086c56b8ab10e760bd41d087ce8c73016c54e804f15fe3cb412f86388f47016c54e80591496042453b87a315ae0d3c17847a3857628341d087a294c3016c54e8059149617542fb85fb1e5a336c56b4a0d809e0aec12e875f01e908ae50683c1086e10e41154a578e7e283e34282ac845714e422c8a570455278e0de8d988457027c049819108aa116423d83d300b600741158317025a278c50182470812092425c8a0f14ca298c0f38a68941f028c04f813709a629824f1ca2302fe1fe43d9876d9da6177a115c093002601f404f805b00b2013c00e831b0456280c1818309025e1db45038a011412281450780cb00d209640aa8de48edb016c02c804f00ca00e40a08a7914ca28ec5338a6d0962032c12c819902c23b6c539422b897e288c4f189ff02fe1fe43b6822b0bbd295e04f8093003a004c18a835b063201f40968a219406288c4ff81391441280e5018a050276293a501c141026e280a506c3b50782027c049801d00262b0c22c8a291e7e0c5418c807d025a283409d8a569e7f016467f81109e7b1d8431a4f379e2e2b12526c05d00b229341df8a4694f7017453d83bf14e10f4e24883d29e6b00dc03083850d72187a515c05d14560f041e68b9a9457017451683b514553c5e1e083cd195d336e15d87a2960301745808cdb07ae2baa637c5d10bc92c061e083bf16012bee02e8afb0782335a1e9c3d318de33f42e882ed0bc6017402d8013003e3c5c79a83c11916153c0f481cd18bd3cd602d8013003e2a742a781cd1e6a2a2278bc54f00b6004c00f81cd1e6e30e469881bd101d0f4e1e98bb185de33f21e9cd5100ba32345d88c6f0142027c049805d0026007c79e81cd07a63c5c1de83d51506079c55b82910b2e34e418b834087a701741e94f3d80ba153c1e9c3d31e2d3ce62368bb69c530d947144f2f837a1fb25d8c05d176232362aa83ea98db017402d8a97178f30cc0f98c6c976331bc79380a3013e017402d880b09be2ec463c8c8d1e5e30225d8c0a3013e016c02c87ff08da2f045e38bb11e5f134c0848e409e4f017402d83bd07aa2a5a637c4911e5217441768f2f1e721744698805d00b6016454d8bc51e4e322261bc05b153630dc0f98c6e9e7717446984f399e6e3cac23e8f249e6f34c478b4f35837a1e740eb88529e5f12447974f3383ce07a455e4f319d920ab2797c05b1922004c00f85d10bc6153c0e68c6303d22bd2796c05d15fe14c45744f2b8f32075c4244f29892233f2793c3c508da1ffa792c82703ae1e4a07bc1db0cce03da55fc1e7157d3c8e18e8d389e4308dc1484f1f89a6180a78ec05b00b20cdc14f82e89e37016c5488c6b03e630c278cc1ed03d2310a78bc78f03ae204a78acac503d2314a789c013003e0732373c5cb0dce354a788c54f03993c3e02d8059065a0b7a340c6230d860f043404f0d8b7616fc0d84f0b88660eaa784c5d50c013c1e24f8122864f059413083269e0b030403e4f0384ae076a339c0db01f904c624d82f3024204c452e4207840e19cc35485829d8b3b142c14f01873a01242914eff9cb6177a77ec7370e46157a77dce2d081d3be638e86829def1cfc38585109a5f12f42f5829d024234ba77ac6f709491bbe25286ef02953bce2e285d89de313dc2884eef8baa0cb43014eed88021042775c4f90abd3ba62be81bb1dcf09f411a4ee589163902771cc6918f615746424ee183ae320a76fc7351a520ab276ec483097e391276dc36b1ae53a1674284e29db3125c2f34ed789a637b276ac4d30c0908ae115873e970315fc18e860096ef2e045bb813916213b4e39f86851b353b461578ecf8d1a1d242ee4ecd890e116a765c5131d931c3c3444ec7852a0aba762c6fb1b393b0e6948d9897cf2dfc09c8b0897c706fc6784b3184ee1672592cb2516560aec5984a5397c62f9c0f68a52954b07a40f38aa49a17342c6cc4ec18e7e3afe3428d989d7b13dc2894ebb80e601bc75cc44b0971009639b870f0a21005600a802503993ade75985da97db01cc0388e0696cb2d945f64eb58d321a42759c6190e9136ce01880611b661cb259ac141026e2cd2609c58b0b39))) (q (q (ReplayFast.packedGroup 6 0xd6c56a883f14b6283409684b1062e01f4207483f80ba016452380cb00b62a5c70f863f1b0e097404980130276284c3ac807d04822a0c10e8aab032a08121adc35b00ba028404f8a4514b629bc1a084c905da20fc09087d894df01740498013062e01f409d8a12948b027c00e8303025928d60ce805d158a043c02e8a710282284c04f809300ba00740098137184201f2519c013003e09240e34a258a3e1b2e2dd8460887f0174573819d158a0164523843f15d2043c53886cb09b6106c05e81550196016c54b8763009e212479582b503aa183a365c05d00b2291c21f819d01c6028c04f8aeb07a60764269884f0896171c230837f144a13662ec86cb07b510fe235847d09020f4c427419d887e067402e84d916662b1226cc19d087e1362518c05d14de29d41da8a7089b328cc26c4a2f876a2a6a508ca15076a2842515cab5076a2aea514c059148a0ed452443b9877e0ee226cca2b146110fe51483cd087e136402e8cb5021a2e82516c22700ed28a602e819d087e32bc26c810d1735288e3a285de887f0f040ce805d0ec213640ce83bb078204345ce419d94521364086819c8573016c54d80bd14c906760ce82b9145a1094514805b00b228c41e38bad16e62e3c0b1843f1636287c0f68b94943f02840498359149910fe01880af087e2e541ac805b171e0284049804f0522165c10e8baf04be1d4a21fc05b03da2e3a0ceca2d078228a41df84d90572109457e8a35033a016450f8163009e043c51180bd087e1b5421086cd145e019420489fe95fb13645148a2d07820ae426d810f144528b651484d90572017457e8ba1145a136c0878b82945b017451683d7174e2e3402c8b7102c6106c05c804f172e2f6a5c6c05b00ba2e34128825f1726165c5d44b9780ba01940358b1708122e7a57eca291467043426c4a2989b2017422c8a29172e0f045cc47298b8e177226cc2b909821ca42d68a3315fa2e8c26c84eb0212308a26ccba309820ef423484eb1042042426c4ba380ba130402c8ae715d2291c26b846b09d6208257ec05d15fa289c5d183d503da32925d1c05d144e07b46534afd80b60f141e08c9115df07b46544acb8bb6356415747298e5228ce02e8a3315962e8c1ea8ba095970f141e08baa946701745198a2c8e530ae4260801f0b5a13ac394810915962e946118469077a208426cc4d914e92b2e02d8acb078a0f045774acb80ba27f64fe8a268b5b017456585ad078a0f0465e45ad996e0f5465a43c380ba16b41e18afd077a2be22d6c3c50b59308e02c8a7715ea292c26d847510412e96260805d00b229c45748ea1148e11ac4104afd80ba0f0c57e45ad87820f1c66e42b9985233141e283c10b5a0ae45d28c23197914662be81bf05663b2428c4cc58b5a0ae45d28c2900ba33141ea8c231969331602e8c23196d1ca61218728996309dc0f68c6c98532e9415c85ad1596308e08484f0959701745628acb077a2b22610c7a314b52fde2e885e2951b016c128824f15192f6e3668dee97a3175478e4ba589160ae25c4cecf1b352dae60d83c1182d1d9661083c118450ae615c83d90ec92cce56183b515912bee1e08cce946f2ba466483cd19a51d9657d85ad0eca28dc02e810d1e2e1d8257dc5ad0eca01740868ac48ecb28dc051809f00ba2bec66b876508b528de15c83d3109e16b402e801f08b20e5c51388450a8e2bec66c8a3715d12c062d382ae95f70ae41e9884f0902208251bcafb13fb07a44fe4a2780ba016c6458f27191127f662f83d518b916b615c89fd00ba28b45d083d7174e2e5c1ea8ba30bc2289c42783cd1456016c5c68397104216b44224a2793fa01745168ba107aa122c5d145ad8b8e176439f873d0e161b842d681e90a2928962a0884893fb2c041e083c7175a2c041dd83c1173a27f421b8b88833b016c512825f04a228dc2cb8a26833706740cd8612960328a45808a23021e28ce51983bd14612c0602c817b0226122c15c83d990420e8442442b989aa07641ec82b914612b963618d811a1e360c00380f28573135415c43b987722b7256cc4f70af2144a15cc3d905712afe55f8aa08d971b2c3a349e782fe1fe215cc1d907a6279c15c8af493cf07640868ac887b32b641ec810d13cd0f6657283c507760f6456c81d900b6007c6678aef15f714747154aef98c607a46484ae587a60ae40ec8afa87b32b644f381d915ca2bbc08683d915f701746694aef87a60ae402e810d19b12b961e289e715b204341e381d919b92b8634282b295b3076402e8ba103b20eec5ce839713fa3c4c5c449fd80b607a45c749e783b22e644f3810b03b232f41e982b893cf016408b845900ba07643b0ccb509bb0eec65841d983b201741158ac51e2e0f5c02e8ac51972115602d8c7903d2314c21bc51d1e25076611581d9086e137408780a3013e01743b08a2b174a2e0c22a84d300ba279c58b813916f212c420749e7813e024c00e801300fa102425c87a3862e04b23b0c22b03b210dc26e810f079a027c02e801d0ec230a4665845502822dac09b8bf7081212cc097476183b208ac21b84dd021e028c04f84d30896118404980130ec2102403e83170f451d8602e840f09621b8e3718bdb02762cf2371c141026e2cca26ec3d50146027c57d8e4109a510de08481d9079a0f5c1ea822b086e10e41e9805d00b60164027810d17a2) (ReplayFast.packedGroup 6 0x4dc74f8a50873f016c0878a6508ea2a7c1cf825304aa2a4c2fe8aa2873f0554065805b009e18e43078181056a0d0c1a2813715262bac52841d98262122c191819d045604c41e18039047a106408780cb073e29cc502806b07b2076421c816308ea18d41288a1f14d10f661ec8322873f0674191822b02620f0c01c823d148e20841d08323033a08ac09883c3007208f45238848847b043c24585ad0c222bc453a8a15073e02ec11e439f819608f40aa836b083e01ac051809f009e094422a839f08ea1b3c57b8e1d07e1184602d8a9a847b287c55d4039826208f41e1822b021e067420486110c7e197c01c85ad828229d201cc19d078604c4115810f016600e40a08a7a807300e41ac80a1013e024c00e85e10522087418b807705e204b431582b51af605042d6465f878604c4115810f0646016c0278a15140a281c20c83bf017a291c0aa8a1b0b2e2f6c12f8a1c8c7f0d64050809300d2019450482390521184611e840902620f0c115810f0c22019450a8a05148e122c3b14611847a102409883c30456043c191819d013e00743088a7514d2281420c8a7b017e18fc0b1815b14f21824527463f8072016c5328251009e1d4c113843714c5184611e840902620f0c115810f033a032c191809f00b6007455a8a15140e282c20c825108aa11d450c8a030c1312c409745ad9aee293a22ac155017618d2141c1c70a4508f61e18323047a01940338a110f4629741da8a58847b0c8c1e184550b5a28ac12881310456043c51880bb02aa0674065804f073e0a0c56e823d06ca0104506423d809e2b745578365008218240ca8a87047a284a1cfc63f073e18ca141c323078611542d68a2b04a204c4115810f146202ec0aa819d0196013c00e83b50832291c141834515a604dc52c8e9f155201a45ed428384a202ec0aa804f003e060432f86630c7235ec308806900ce387c1418aa914b22b4c10e8e788c73197c32e8d7b0d9a0e7e1cf80f28b5b0f0c098822b021e0c8c0ce8a3106b22aac0a08a1088ab016c5178a9487870c8c1e383c107760674098822b021e016c1e184550b5a324c6438a1f086e30da2d6c3c103da16b40f48a1f189116b60f683c1078e16b46558245107d16b61dd83c1086e287c0f68ca288ab0eec1e083c708aa05045b4843716dd11560a083c100b62d4c0f48b4a87870eec1e083c700ba016c3b28c0b185a10dc0f48c0282630674115832301c6016c02c8131078a0f04648811315de028404f801d143e3aa45b68317025a04ec5fc413186460f0c1de819d08da038c21f809f01260074009881f025e04c452e87bb0276285418b807c878706740718059022608ac191819d07862bd41da841915be16b422a86a50ec2058431c8ad68ec3032c027860f00ca01ac50b840915e51a9605980bf142e287c55e463982b6291452f445586462bd4352822b033a032c20c845500b62a74050809f01260ad415d8ad7068213ac2fe8e2714be019c3b0815b0c722af23b0c32315ea08ac0ce80cb0832115405080930ebf0c5c1484639817e18e2352c22b064606740658af50832115467f45ad80b62a74128825f157a165c57f445580b62a74027835f06aa2af456b8251017e0aec0b0860f05d61d7a115c455033a016452180cb0b5a2b2419184190456058c23a86a515662b5402c8a4300b62a4404f8093091606441ab82df15820aec3c946a580b2290c02d8a9104a202fc79e422b95aa11541918ac90b5a016c5488059159a13a411587610f321a9416f4761959a0164521805b15220aec56086a58bfa2b44298884888ab0c8c1e383c100ba016c3b08c7d197e07a421b8c5687af016408a435b82c611d4079432380ba0d6c19183d71e2e32d21ebc35b00ba0c8c22a8cb907ae32d2316c3150259115602e832308aa0d6a191c32306b6017431686a513fa329c1ea8ca493fb1a941ad81ed144d1a9608783228c8b058c07843d18c8a0f341e88cd48c8b331c1eb8ccc8c5b01740508ea90486043c4fe432386b6067402e8a33182e296c6088a1f00ba2cf402c8bb50196016c60480a1013e024c00e86e3025a0bcc5748c1f02c2097415d8e1f0c8a07a43528c0106460d0c148821d046e18b46064ae9803a027c09682f30142024c02e83531d3e30346dd862d80b60174604819904ae02bc3168dac94b70d6c519805d00b607b46044a4789aa291a519cad515d2067402e86e306b628cc50f8a5a95d30d6c02e805b0f462ad45a88ae903da2d8a575c0a1013e0c0c1a04ae980b601745a880a101260d6414881e904862d1a56ac19d01c62ade02c8110956b05040ce47a3813e024c00e80130f4601f2555c0a10126293252dccb100ba31b451ac1e91889284e0098dc2907f0284049835905210d6e02e819d158a0d6c41f8a71028228d45094a4789b6076251ac05d0126004c03e821d148e28d45554a4780ba01645238155019603cc31f8d8700b62a5c04f801d04ae06646d682f3025a04dc52d4a358126004c03e805b00ba2a5c51a823b150629be0f38ab6946b024c009823f00f9283603481990c1120fe02e883f021e2ba241fc05d01c6027c00e843f107e04bc52d483f80ba038c21f883f1426024c009807d103e048418b87ba907f0174506813b14b510fe23d8e4086b7067402e8059148e2b1404f8093003a004c21f8a3515d211ac2408aeb09e2)) (q (ReplayFast.packedGroup 6 0x19ec7744a45897e39644e9467599520c5c0e083ef117e15ec2f4874f0e3a2ebc4ee857f1dd5088e27c8bbc8383112c18b822315a617cc17983ef097e19d40e08caa8ceb088c25f844b062e2b4c2f982f307de29140e0c67509d60c5c111844b07de0bcc2f98ad30cea116c1bf8e4101c62e940df81c1112e1dd624088a08ceb11ec24581c18cea07040df866d0e7e177c5b68547132919b62258ca6838313dc2258775112e151c2ef873f0e161a140e885130a222b042af81b703820dfc1c0825b08c236b4071866d055e0a6c3054a4588960c5c1118ad3175213ac18b822308962b4c25f88b313262914657c48113552ea6245847b097e22cc4c98a45837212fc52285f30bbe1d2413e8ba8974b2e9450d4ca78e161a1450d8ca505653006653855e84470c5c2258ad304461d446008ca987de32a2600c5e912ae3004655ce5912d9300639a87410906357c4b947518af23002111c3ef195632a472c85e90e6a1d0422584b50236088c071845d08f6391467585c5167a2422111c5e90ea2196439a8d29029a052415982af116616bc1118854995715e42bd8899175e22ec2bf84f90b8a2ef44514ca99602329e2bf8bae994b0dfc07184609947112c0268c9380921182643c37d1579294652882169893181455e831d085e2974623c59904ee14e430bc6170bb530de14f8312985b15e47488ef0985317142e389b6984715f43824c218b720c4a5cbc57d172d2af6203836f157a01cc3028339067602ac2ce8c1f8186104a608cd0d1de129462808a50981b1a346734bf9880e2fe47164c098e1a1aba3bec2950e621df2601c1bf165530062bd888a97f3006c7824bd585060df42034bd383722e3a5dec3a10a8212045de4ba7974e1a225e7c5d11a912f1e094833b096a16dc3014bbd977a17725e2c7130e792ef63a287190a652abe27a85cd155d2ed614a85cd0c252ebe30285ff0b6e0c0c25a4bad943e16725d4c6b50cfe1a341a68ba904692eae18e8d54975305041594ba78e1e20fa5d2cec905652e8e6db859e97430bb47384a5794ae33aa5cfc2ed0bc92e762e885fe973706fc1564b99837e17346cb4b978b9a14ec6d14b959a520ac25a5c5c516952e4e0df8b8f852a0ab25c6c54f0b310a0e016801b05050df6054809906f92dce21780aa86fb0a4452e428386fa0dbc1414b7182fe0dca5b7cec905612db629d8ef296d314e42cc4b639ab217625a9c453025612d25a8c1bd1ce92d2e29d85da968f07644bc4b3d866e2cce2ea8602965717a427b85791a1a144a52bc29514ad2c062f484f70af23bf257fc06700ca08c4758853116552bf604c840695ef08e42ce4af3951a1772578cd590bbd03e607480f895df138c68c85d895d725d453989b295d30dbc248845a935f120c24089ae95c30c7c5264ad78072206a3efc0390fbd2b5601c881695a7123c34a4a318b8e28c2566c0e3055d2af60108abc958315e471c4abd8146101a55cc8650b392a8e2f484f90b8a1cc45514ab585d60b82557c2951b0a3b1a555c16f01ae04ba554ca570bbd2a8e39f85da953f1c1439a873f1a522c042ed419d89ea067254cc7211a520aca54ac68305592a36570873e950b3b1c73b834c94f702fc3034a79869a36942ed46fd9a6a1bf2539c17f0dfd297e00d81cc94bb10bc2ce4a5b8cc6045a52cce4b1a823662393c5cb0e4d29460d08522949f1a341574a4d9cb633aa525c1c50a4529262a8839107d1291e69482ae948b15044e740f580a603d2521c6a105f921562f48854947734ac159414982fe052251cc26f0b35069e0d3826b043528d62e88602946736842ef4a3188fe3912377c4bd0ddd12860ae84a08c7302e431c41d98a760762340c0b90d0128be2a18ee0945b09647174a2b8866386a3a6c41d0e99185605c8614807700ec51643b9878e0ee2514c15f1e0d289e2138ea6943f099c74e420584b208123a1c41f0e851d8e0d487628c23013430843d9882e0f6250ec1730c1108ee061823a943715e4747472d815e1cb250cc1731c41285e2b58d22942b09ac6794675942a01940348779108e19d44264a158ef206fc4234a1380ce01a47254a11886a09bc0554a0d941a2a140f68c46941b079c0f48ab8941710c47184a07837e08ca502c0e30565280e24384ea8ceb08cc33a8e4694030a7c17049fd865a3c2241fc53f037615f473a482184ca078a40fc029002e0732318c6310002002c6f14799818629323b2c1e304e637323b1c2c703c11d860cf81e085cb16fc17246a59a0e0182331cdff0231197e0cc8f028c7f0f041e8463987aa37aa308c2370a3a072e0d081ca8b5b112c25a445582e639ba21bc4bd1ab90f661b383f08787069c68f439f978e07b451a437986f20d02191c50307fe15c215cc26503bd08ee11d823d808e01f2115c067019a056c6b941d98b8a13d477b85da833b0a5467a413189ea14ec2ed873f0e161cc42f78510807301641918039026206741e283c117a5067602c8a4b077a2922098c22b021e016401c8323026228ec01c8059033a2ad450087a3026e28e2098c05900b60f041e3813117aa2f1421b81e9177904c602c8a2907760f045e74039807204c403a840e82630c8c0ce822b02620f0c01c823d0832043c02d81d90572299454c8a07148e01ac1cf8a1f151d0e7e02d810f14ca0554065801d073e18d41298a8d1526) (ReplayFast.packedGroup 6 0x12fc2714ea980da01cc2084ea780de01cc25c4ea5893e299a750c4ff071a147a74ec4c109d93a4628081c30a413a3e1018e549cf3163c723859c845f080c11745618406389477c85609ceb0e34226846086df01cc1b7409d812202741484e7184c6086271ec0a91c79391e13182690ae5391610182f69c3b13f42908e1d009a147a6b8c0a51ae138f604c82909c770a0c2034ca58b7a068c6524e3984062962719c0291c650dbe1b7802e9c5f0c94353c5850d521a9a477c8ef11f10a9e15380fc9c5b122c23146878d0e0ab2170c2e1020e0ba2530c47514c1388627e87f50aee06847104d23840608ca5b5cb6b14d52ace5598d229c5709f41164e27837207ea712c1b91b3138862bb858f0429387627e85771b7214826f7c2a11bdd37960bb8116956737945594def854600ba6f5c27303bd37960f981e71521327e5678c9f03da320a559cc6b1e322aca6e6c2a906e118c602b86309b8735fc63581f1156536ee17682e09b6f0a5c14a88ca9b5b150c4244da58ff236862a187f29b2f1a1c6cc4d85833212826bfc1ef03f22a4268fcd1f081d357e0df88c0987f30fc62d855d18a9357627b855e9a472a046188c4383da310a5fccbf90e9d332e66582349a3f10b47164d198d9e1b5a686c4971ac1341e19c85930c0133ce14a8cf31d192dbe0df8b6f143533ce23d845d01c634fa1a5c34b0a2533be1c7840a99d70e242304ccf8afa333a511ca230a25333e0df87350e1a34a415982ad01c616bc667846099bb15e466c4c8788fe321a66dc57d0af2230a511c70f14451df62e4877c99b317646778ebc99af2fe43414cb7946a32dc2694cd3837e09f4117448d891a178a667c37f0a2d333627b8560999306f46644c118bd23042665c67f0e2133265c78ec91d7933162f585e9138d32fe27c88ba997b075c29a4cb79a7210d451a4cb1885a134a3adc05d0eb532ae0df8ede995314f473a45638982158c51a4ca786ee0ec2652c51f009a071a2a9c4990aa62fda643c5c71c7531262bf84c1173930a6054826f1da9300e2bf8f2298030fbc1bf840a97f334d42524bd58b2216625d7c5b90c012ea614a85c9057d2e9613e8346973717541784b99885a10bc5ce4b97886a34025cac2a5054e00ba5a9c5eb0bd227325a3c5eb0bd225a2579c263042d23be22288ee95d7171c2e488ee959b02a42694abd854a14042e04a8d80a635fa4eac4430b622752539c5c709023912522c1b9055927565668460916f1c14453c6ad0699215623b86e50de519b652285a10b563b421beccf10e7e16bc507434b8b4e3cc2094ce59025106760de8b8e828b2a342ef41298cda0514094837d062a0fbc59e8317069621544dd89cd1122230c4ef89e1122611142e785eb0afa067242ac8b710aa29cc25f88a718521774722873f0bd616ac3428b9b115d22de4e088b713a2275448285eb097a2e5a54cc31d0c2d29ce23d847f09061a544c248a7897e21542be888f115e29cc4534855897e2bac4e3466d82520c5418b8bd48253396442a8128860706f415941d981c612447204129889612d4094814500e60fe418a8ad315aa2cf45d78303062e164c2e180ab0cda112c5698a9906fe07645798a4715792bce4ef88c31346278448981bf0afa14f45c78ae99d9239d255ec1d90bba1d2435a8abd12ea223c2be8b46957b05fc1a68277123d052625f814883b327644e889d503b222da54cc4130186247e2ab859e8cdb170c2da83970a46118422d81b301c611ec48f866d12fa230c4898a7982fe09f45424a4788fe120c4c241d98afa076248fcaf313b105160a2891f06f9128e22284a286fb0df4203837b15d1247e0a28855889612d42e8830286fb0c5418b837c8dff174c2488d4e828b39640a2434b8b6e113410fce19080d05160a286ff062a0c5c5ea83ef167a224410f85790bd20bcc58087050afe1ab455e860514ba0c742cc82770a72300c48f88b902fe0d2a10fc5e9117e274c4bb89dd121a15ec0bf84f90e0a1cd442a86ad1a520d3410f8b8e937f11144dc4891897e12f44e146ff862a1bfa3c0c48313011bfe72c86ff09ee15e40a28b3d062e1e041f78b010afe321a3c0c4bd097e22ac47c8b99137d1bfe0a286fe8ea305fc53c46ff862e34541f787811cb22f5437f85e90e6a1d043a8838f07d20f9c29c847b0bbd1d462f487370e461cd43a08751112215fc2af85a309f23b744cd48918bea1ad430285ff063a170c6a289551c891d464e789930b8a15042ed46ff8af61d4445688b302fe1bfc4514781897a12fc5ea89c512ca26f42e28c4909de10bc5fc4145862a051233acd290e1a0ac465285168383038c76341458cea051418b8a9907de07041cb844b08c2038c25a889112f615ec27c8baf06062cf42bf85b511be157c42582950e4206cc5ca41c1872e112c23081c101c60ff425a811b16a617a403983ef148e052432a865b1a5217d4763857b10f61e0414f8413008600bc2808b6d8baa1702523c5e9117215ec71e8a4695330c5c54c4971897e25c254cc4bf072e112c23081c10be6038c1f788b903722a64523c9d709f23002522ce450e6a169c5234675889612d40a2839708c2038c22d847b0cda0c0e18186028cdb16d42e1884b0bba06cc54641c189de36542094145862e070433a8a45097e396445c8971037e19b43568dab037e050c0a282b30d12)))) (q (q (ReplayFast.packedGroup 6 0xb41d84f3d883210f2798c5c91b162e3a796c1bd037222ca795c5af055931762be8c5c804b13d40124f2781721ce2608c57918213c962e48ede9e4731cc2cc48618b3e21842784f1d831613c2303c6cf07e1010602086069d4f3a9c2694f19852e3c3e10182fc997b173465e4f078b161662713c82d1042166a6cfcd9f1c4d1c4e14a85cd03ae291429a87130d050dee1bd84ad080d2bc60718d9b08f62bc222ac4b908aa12ca781c31d05ed31760df837c950f2a1c1e28c5c9dfb06f41be4ed5872e116a639c4351da931360eb8efc957f313455f8a8a989b31cc0f681e9189931ce61d81f318e52a860fa81e7154103e6225829f025603e20c1c183065a3c241b081891cbd220e0de88829de3012c22d4b3b9e063bc459d4f0382822cea77bc26f04351f162e681d70f893bce7698602970712242f14b79962e2e0c09c8b7896772cec09b8b2e9de304ec5ec4ed1837a06e443a4eb7806a0182742c1e303be0b4c6b340cd819a03ca731cead042937467568d209adf094c6b74dcd88da12126adc03100c134de245811909da044c22e82eb02ee19ca695c17b17590be614e82f8979305cc0964b2d80d2019c5964bc3805a00ac6e6462f8d7a18ba5cdc42b06ea0ec2270c429083a1382592c4290b1127a602980550585279e29d85369077100425c4835899212d2416c27303c5201625e8d2a86fb0df41a5c5a306950df61be85da8fcf130c73147d3882e10f23dfc04d039d1eee25f8e848b1b29742c685708307060c19583608f5f01341b747a99a6e12923cecbf708f61c1474286ad0ac51e5624f8be48f2714c42948cb88ec71d8c1d88ca7005a0b4c0f04787883e0dac1d24219843208540d785708ecf035c50e462d82c63742303c365076e0e0a297c4fd0ae5149e2c5859a845708ac35643d38b1615ca09ac38f07cd013e2e88135009e11ec02c8cff1736045a027c04f0a4e0f4c7784527809e149c2e8882c8a4f174402785d5026a218c17887af091a017429389e719fe305a293c05b00b211d40eb8bc088df17443fc404f826a013c23785c30a4e17543c587df052a3b44071879c8a4f12343f384c30fc511de18f89e4809f12340bf846f091a12fc2e1848d0bba1d2435a834d0e8e1c0c27380bf009e0d24129816508361cfc3298e430072181a237c5d5091a170c2ee87470e063af409a85c300b21e2c3ef8295091e33fc6ad8ed0858300e43ff422b8d32279209ac46f1dee1234051809f0a4e04d426985fb0c5a0c542e185d50bba1d1c381873f0d0a16dc04980130972100418c807d097e138c160870504561ea42bd8766845708ac76342c18bda17a43e941359dee1234293846f062a04d42db809f003a04b425a41358b8617542ee873f0d2e024c009831900fa04d43c987950f0e066e0908dae826b170c2ee87470e0612fc271809f003a04d414a8ed103360c74115c05b00b204dc0a08b248337170c2ea85dd0e7a1a3c3a387030e7e14bc25d84e1017a17ac370868f0d2e1a64342804f052a0afc16081d7104e1f3c2228ce11b5e366c6cc8dd708ee066c1b5841f007e095c115452f8f2a34f441d4527891a11fc297446f891a3bdc23787bf0986130429385c308fe177439f84710986130418a8ef300721a142e185b70f7620142f682971b36123c39880e309ea117c1ca88348f7f16dc01c8ad30ffd14be01c87ff0b6e14ba3ddc7bb09861efa4f2c29705f11e762478e408a5f11ec34a446f9dee170c2ea846f0f26209c14a8f250a863adc161446f89821234261846f0a4f3bcc41d446f891a3bdc23f85c308de177439e868f0a4e0a540eb82c28a4f170c23f85d50bba1cf4370847907421cfc342878f1786149c2e1852e8a4f016c02c89e90c26149c27a8bc90aa21e72297c0590a5e184c4f281e905592f0e2ea8297062a1e1a237c48d098613042378ef300ba016402d8bc30baa075c3ca4ef38b6e3bca77ec29d057d3be61bf83e699a30eec6684ef78ba23bc2779c62d09693bc601c881b0b6e2b4a775c46d187139861ca8dd28c5b027c00e862c9b5b06cc0a2484f8bda0a5c30948498d0a17b414b89d50c25202e548853115891dde1f18460891b1ddc42780391016155424687770ba2213a422c4750d011f1614e831f057d1dde01c880b1cc2154442287771b5a21242e285db0e7e1a1418b89e30f892f8e1758f0e8eef212401c880b1cc2154442284f50b8a36b43bb857d17c53b66145859e9cc3398401c880b00ba0fa2730c039071e202a524c05d149131b613b81b303ce31b2365c6cb0a4528b60ae8a2c9abb15e46ae4ccd8af23332058c5791de100ee058803a9bc7174c1768ed8893b17ac24e460f80a6183a572c05315c91ce61e6803700c11a0634083c11a1e1ce400780031bc534ae09084a48f5b1eb45d6c48b09e1243e26684ee919f10dc6958d9a8f5b233c3d687a9121e17fc3018e1904ea3982487c4cb119e1eb43d4890f175a1802487c4c9099613343d485931c6a347a467c18d11ba16dc2e1890f0ba2244c467887911ea05ec77587490d6a36aa775c5dd169611ec240890b08b60e5447548cf91ea0c5c46782971dd2366c768868d08f612043a4845b11d62d2c1ca890a9dd3038c770c48b08b93b7e72d85da9cbf164472f4edd87f212ca76dc4cb1c313b561348e9a9da70cc419780aa9d9f13242774ebd82fe) (q (ReplayFast.packedGroup 6 0x2c5c5908b9b075a2c641ef8b1b093e0f6458a42a381022c942ac82a2874f3df40158dfd162e2c440ca8b0b0a62015406b8b0500ce02040ae8d830c42360473783a713fd0a8e06b8b0502ba0654585805500520a24586819905ea0a8c102821d13fe07a47198b088547019c04080c90cde361c32186330246109c211849b162e345458c428984360c5c10b41959ebe00a40f24081849a0204046c02903bd022618b83c306250206126801d004600a407a8b0b04a2095c5878b0d01120204432821681032c2c12e8b1304be2c8c7bf8b0b04ae2c3412f8b230ada2c642ac825d162602041878b0505e60234064849f1452193c36983f481032c2c1288b0f01ea008c126808913fe0974589801d143e2c1c0558b1b04ae2c3412f8b23011a02040158029043634841448341054617f46d38b1f01b62f5c5818845162d0226585825f164610bc58c8433162e0dac21a8b1f04ae2c341288b0f04ba2c4c0448085049a03240148595042e086c11b82f3061e2c2458281951452192c305803513fd369e2fc856b0b8135f62ff85b50ae135de0b28d7d059a2c4a64fc16302b22c0c7bb8b0698b3014426b841b19f21b3436a874a84b7107458c825b0aba0d9c62c4ae583e227fa363c1591b811a962ae8b0c875305840298cf90d4a1b1c30e86210c7a03c400383a91646369c58b84190e77096474146c799f21ce458a837100c20ecc1e083ad162d1a9601a8eae875310741308d82874b015458680690c3a1b3458882d99626058458181570207040c583425b99f22c640edc417087505be05a806082d305a40b2816302b22c4c5818b070782109c0b78cf9020a2c7423484d7075105be2988b0b05b220820b4c3c119f2109c02b825b00d2023c31d8d0f0d8e05a42988b0b10420ad47c28b0308ea003c316416980d2096c213805719f218ec36386cd0c3a0f0464f415195ca0e9207ac9ff01ea2c6c0b48b17014e0f541e681db163903d658d8cf902d22c5c07a8b0b02a2107420d841716462c7c58c817702f205cc1ba8b0316262c1415d89ff1aee07c46878b210c46384c39c8b1482a327fc58d8cf901ea2c2c0a880670002001c582816f02e22c0c58986a51c3d054607a8b0b0e76054459180f5161607b47bd4151963633e40b48b1701ea2c2c02a8151014e097c6c186210e72375458a4f6f961e3a067b58b2099f302e44ff473b83e22c820b4cb1b01ea2c2c02a81510e762c0c0ba816f02ee05a45898b05163e2c1c12e8067017a27fc1e08dc0874f018400283a68e772c6c20c80f51616054439d8b07017a3dbc23a8b1f02f205cc5898b051d02097415d8f8e875333e41d44f6f96361cec5838419017a1d8e34089fe8e772c6c20c80f51616059c0b6816b13fe2c1458f8b13017211d439d41db9c622c5205bc0b713fd03d60a880a513fe3aac75881e31612076c58682b51ede2c8c034825b16062c4416580f516362c1c7b880b902ce3a0430741f988322c6a0edcb0903ee07cc0ed40f5814a03d415a81e281eb07e459089ff016a2c4c0538f8d161207cc5878b110b2e2c8c07a8763162d03d60a88261084e03d423a8b1f02e62c147408f8f80ce183a07ac0f500d23a0a0fcc9ff03f207dc757ceaf161107e64ff81f9161d3e360528eaa9f170ad40f2437b8ae60dea7c4c17501f93e1e23680f1163a05540878b069f0b099475781e31ede2c22335c0c50cd53e0e20b836707e53dee2cb8b0e83b73dec58740f785ea048a006c16100a60aec0048d831b26199400681da8013001c00480f69f033b0c5854f7f8bfa2c7a6e0c41b1b813df620e8b1a9ef7165c5904f7982ae094c366425980d209646c14f7782062c427bac10716213dce58d8f718832105c58b8b9b16313dbe0f48f6d96220b445854e7d86e239f27b5c59716453da61a98b109ecf03f45814f6586be2c427b1c0bf08813d861e089fe9ebf0b44588420784b6081a7aec42d06f53cfe1658b109cf70ad45868e7b16093b0e0f689fe9d073ac45864e6f820e27fc1e28b1c9afb040c58381531afa2c12709c3df1e152bee737845c95eb397c2ce4adf95ea2bec56f4af5876a0eec57a4b778bd2384a59dcb3b16ed279e27a89e69c2717ac2f6893a9b8f155c2cc4da788663cfc6f54ca58196183a64fcdc70e6510f621e8c598dae1b3c1f94c2f9b7e01825f3c0b91c252f5e21983b096ff369c21e4abf84b63a0a547c63515ca003e00783a483d707ac62c8c8303d22b3a0f5ca8f03e207ac5404a8f986207dc54844ed830a13b253fcdc3193d29f665281c883eb037409641ef957e07d461781ef157e07d46178a7e83eb2afc0fa81f703d62a3a0f7c1ef14f92b8e1e083b515c52dc61cb8ea887a312fc5b843c78a720f1c1e84b7597ce2dd259bcb3717ae04ec5bf4c2f83e207e40fb8c2e845f15ec1178ec30cf13d6e22284a49eb312fc2f68db382fe22da5bcc0af1b651b8e3718b7880df01c40378f57866e30da7aac07300e215da7a9c49917ed3d461c88551082614946c4859e95ef162c57b83d29e9f0e5c3654cc98af23322527c0b1185a1c442d38a4e9e9b00ac2288bc989722f242594f4b8be63bf62a48efc9e9312fc25e89629e8f01c40398df894970e7452541c38a02070c425429b853603941574705897e1c127a2c3fb0ae1283e3858a0f0b5e14527a1c16b0c053d062588d009e7f) (ReplayFast.packedGroup 6 0x2c5a0a8c42b081903de06d8b0a81df359c0ef40df84aa360a005c41902aa0ef423680df00162a3a06fc3bd02aa11b40a840db90422c6c05bcb11056a0b4416582d3058e2c0c1d48b12811b13f4291408186da384a02acf65160d00360ac8420801300ac0af8b1701b62c1406e80df001210542138425083e2c8c58f8b190962101c2b483f480130034591808d1616002458f801d004601545838c7302050156077800d164607e41e180b700aa2c0c04080c902aa18d2006c3c3016e057c58b805516062c6c0068763160d00360778009163e007407b8b0f163602dc02a8b03011a2c2c1e1808102be2c5c298800d1626008c74d83571ec227fc2168e3d144e07a458c86c516121bec11b86a50b0503de0468f8081df02dc0468b0b02be2c5c02a8b0301020f0c0778b230a620034589826701ed03be05b808d161601545818081019209d41378b13161a058415d8de6816f0f0c0af8b1700aa2c0c2368b1d011a2c2c0048b1f01b62c1406480b702aa05840778b07162613a42fe89ff02462c8c58c853106d62c6c39986c31a1e3e1c58840b7811a2c2c0ca8b13016e099c081cec3161d02de05b81f902062c8a05bc0551606023458580b7032a2c4c0048b1f00a6020431d86a903ae17f42c38b22816f01545818081019202da0cac05516060234585808101920aec05bc0b7032a2c8c0fc860e832b015458180810192183c081c15f162e02340818b0a816f0234585815f162e02dc0348b0d04de2c8c081c531046102de02a8209160502360048b1f011a09ac5868273164601a40408265161e02dc02a8b0300a609c458981610c761b4c0ca86cd0cba02a407a8103160e0d140b0863709a5065606d8b0502be2c5c24d84b10e862c62081c08d04d62c34034808104ca2c3c05b80551606014c1388b1302c218ec3698273164602a40048b1f01b62c140af8b17020611b458e84e90246340458c849b0e85040e0468265161e02dc02a8b0304e22c4c0b0826b161a01a404080c90052040a091c42d1e81002601480091616048c1388f8b00122c2c091827100aa2c0c0b1815f162e11d406d8b0501be037404080c900520f0c6c9806900d62c3458c830f034e07942b782db0b81048e589815f162e032402a8b03024618b46bd80091616058c02983c30e75048e0048b0b056a00a40f040099d862c3c0af8b1705722c8c298812300aa2c0c0b1847501b62c1404080f5032a01a403f8009161a003415a8b1316220d4c18783408247057c58b8055160603241318267161a2c4c15d81230c5906561e1819485733b0c58780551606058c0af8b1708ea02040648269078618d40fcc0db160a00ac014806900d62c340fc8b18854715b477b41f9885e15b410d812b080d065602a8b030102058c0af8b1708ea032431a40db83f22c8c06d8b0b00aa2c0c0ad806702be2c5c04080c907862c6c20c8a610c1e065458f41f98786015458180db1616057c58b842702b6020403380531b3a1bec6e740db8052036c05b82b9161d036e0fc802901b60a8a0fcc15f03f10a8e02a8b0300ce056c104c0c90102183a0cac2bb0bfa2c4a0afc02b07620154581808101921054218842b163e2c6458d816300d633e431a8b1b19f201545818053082a10c458f8163010210ac58c806b0d9a1874015846b075a2c741ee8b150e7227fa091c6670cbd040e6c980db856a078202ac0db00aa2c8c1348b0f04e63e0202ac12301b6065458782651616015406b8b0502be019c0408f7d0c662c444ff80b50205048e06b8b0501b6065458782671626098c58682f504ca2c2c0cc815f01520204064802b1b0e192410481230ab2157424d8407163106567618b0b162200a416881e082bf036c05480d7160a0074011815302ba2c1c5898a1f01ef09c44ff8b0f03da2c2a06dc0db162e0a8c70d40db8046007407a82a3015602b407b8b13032a2c2c02a80d7160a019c04080c90056036c59185311d86109c5878a1f13fe2c1c58d81531622023c6ce86151c12190c37d8b1905e6048c24d85890ab2101a06dc02b01ae036406d82a30046007407a80ab032a2c2c32580ad01ee2c4c02a8b0500ce02042fc85c10bfa2c7c0af863b0da63a9458c856916490ade1668b10854703dc5898195161602647618b0f162238241a9875e851310b458c40f7832a2c2c02a80d7160a019c04080c90052057415183c30c16190c07b8415086610d4217863b162e2c7c58c86d3093e28a41b582f5074e0fda07bc60b0c860a8c1e180d7160a05740ca8b0b019200ac014864b0c9e0adc58c884505121c7c586849b01ed0ade01582a30c9e0f0c06b8b0500ce02040ae81951616015406c80db0c963674338860b0d46190c06480290ad60a2458685f703320bd451682050b82128409182bd056e13cc2bd849c8ad701542ac85f70b8215ac337464f85460f0c06b8b0500ce02040ae81951616015401580db0c9618ec369860b0c8603240148b1f1b0a2c6424f8a2905ea2c34144855907ee0dac3274d85960a2114592c4b5080d211602a85590ada19be6c28b0c8c9f2f5c58b464b97ae07e60fc8b168c170f0c06b8b0502ba0654585805500ce02047b9808e87eb17dc2e042a385460f0e67c8b1a874f15641448b0c85472c8c06b8b0500ce02040ae8195161601547be863b0da6367437d802b074e2c7c15185310a52))) (q (q (ReplayFast.packedGroup 6 0x10ae2158adf078a0ef41db8adc885728dc21583cf07922b9a215ccc707aa2b6a211cf371969108624484ea840f16d42de820684e309c40f144158de21ca21fbc4cf1c310fb62478e6a87870fb46e283ea8763046c25c43a9907e30246d543a7891211721d2c4bd02422fe21cac31d16650dde18f82f9026e29321b7c4ef030a062c72f85ff0c0a16742ea8267068213bc18b81290816103c0238f0486bf13d429e853286af01ec68f43538a8a075c647432589a235f217ac0ab099e16546be42e3899e383216cc24b062e3bda16acf230b3d0b3637f886f052a0b3434486830e321a3c16985390a9e226444d84f503ae173465e8c03057d0b4e2488bf685a3084c0d842cd8dfe070443742c99a960afa163c5c91b450ae60de87370bea1c3c34682b8857b15f40df870b0d0a0ae67958512856f037c2dd883a856311fc66c428988fe1ca2143cdf30aed09ce6188c4f05762eea135c4190d01097e27a85cb0b65096e225840108aa118206dc4fd01be023477681a1008a08fc06d42598722149212bc53b0b8a3632128c2711c0508de2c589fc840b1d7430141998332190410242098e6a16a4288420786ee0eb20cac1bd032a0aca0fcc5d10aad07de2008e0683e3141406f41e583ca07c453481e9180907c60f981e714c907965fe8a6303da2fea0eecccb0a25069e2c78e00833f0e6423041978b8e17144d441959d9214520b4c07300b609cc5b9416182e632c20afc5b70b7e0b8a0a8cedb1e3a02aa091c2970af206fc78c8203140e04ec1584103845a36c415640f7871e118a07ac39508be16ec6e940f1805e141410980df880215da06dc07d012e346c10b408f88360594366408b81a204ba02ac0bb01bd009e05e8e148013011c1b7400785e2178408940038006001c585825104be2b947b740078006001c589825301b5000e7b9805500062c2c003cf3f004e025c0f1400380aa00245818027015a02644ff805103da2b940f48b0f16422c2458880c506a62c6c5838155000e1b346c1861d1b021ce40478b15000a000c30781d70e66022a003c0091606009c0628b0702aa01a40338e7b000d023e01380ad013227fc39c8061162a0f541e08b1d1c622c5a02ac0091606009c056809913fe0144589816100aa2c3c58d80f116160aec0f881e91642023c58440f180aa036e06d8b0e80ab01544ff81f303da03c4584819f161503c6013809713fe07b40f28b0a80ab03c402a8b0a816f13a40914055804e025c4ff8b1b016e015458740b7816e27fa078c2b500122c0c5898161004e02b404c89ff00a207a40f881ed16122c845878b1b011f001c366860f0c3a000c39c8061162a0f04045cdd5162d001e0138b1b00122c0c05689ff00d2001c58680f10c22343c58a86230e71002600480f501fa3db4081800901ea03f404582b71625022e0458b17001203d407e8f73056a023c58580f70a6214ac74040f7804e02b44ff81e916120314583815700a238a40f88b15164218440b48b0c811f002407a8f5f01f9022e7ba808f01162c3a047c00901ea03f40138099018a046416a82c9194d022e01382771eee031a013c0271f02009c04582731661022e01389ff00ab3aac0f98b08804f27fc58780f716362c3c02a805d01ea065c013841d082e2c8c58c826900e602aa013cb0f02a22c847b58b0f004e023c5868257163633e44ff8051011601a46c186650cbe0ad40cb805500ba002407a815f163201cc0558267032a2c4a0afcb0f004e023c5868257163633e44ff805102be022e0cb808f161a06645888b0f00aa01740138151164203d404582d904ce0d4c0558597052201cc591821d163215741034197811e2c3412b89ff16222c6c67c8b0f00aa009c0288415086210ac2198b1f16322c8c0af8d7702c62c0a0afc55d00d23b12047c9ff162207a45848b1b19f22c3c02a805d02a22c8402880f51bba057c3088431085610cc1af8353162a2c7c58c8b23160e2c4c1e6806b04be055c6e04055962e009c4ff8b1b19f20f0420c8055011e2c620cac2bb1ecd05a612c86650cbd015602a80f500e6376458589ff02a22c840f48b090486072428e841282bf098c790408f8d7e372202acb17011e015471e408f843a05440138415164227fc2cb8b23163608e41218b0d1612065c0b48207163e1574144405586b22c42013cb1b004e036c58589ff00aa098c148823703d22c2202accf902a22c842cb8b2301b62c2c2988b17011e342458c89ff161a01546b58b1480ab108c02a408f81b62c2c0a88b210b2e2c8c12f83df16362c5404780f500ba37745868b9b1636107467c89ff163201561b3855d07e61b443108738804f036c5858151164227fc07a8597050e0a2c5918b1b04be14c458b805d004e0ecc1f083df163a2c5401b808f1bba02ac586805500e6096c1ab84df160d023e218842b163e2c64035815e804f33e407a8f7d068627fc02880271a1210c458c8b1f00d63da45898165011e18ec35186a9064a161455f82f30ab239c4586405593fe0ecc58d8cf9083a0e940b7805482bf0f7c58a83e1163a27fc64f8c58804f01740558027075505464ff815101ed036e06d89fe82a305446f080f50a5214ac5918b1704d21d6a0a8c9ff02a2016c0f88b0a82a337844ff800901ea07c40fb8b0b16122c446ec81dd033e0b4c20a82c7078639f458a81511c52) (ReplayFast.packedGroup 6 0xd640f742d38026007c0e3831901250b1624b82c4859f122c162c09300b2063408b41998982128a09ac093021706346f440a183d22efa049c093091e028207ac58b1661024e0498135104a0b3c4138093826a024c08582ed01ea214c4318549033103d609a809302160bb407a85430a7e216a07ac5cb0216024c1628bd101ea123409a82ed00b60164167885b0f960a2423f874917121e4c35a80e3022605ec1a681f303ce2a72167c10b0142024c5e882ed00ba0b3c77c86e6859f1c44387868d0e8a278c32587d8858b04d4050809302160bb402e83eb07ce14e41bf8199058a216c3738bd10e221f6434689e2858b0284049810b1bd204240bd80f50c961d2435a8349063a016c02c85d505d216fc22e4199826a024c08582ed10a6218c2e385db17a21cfc32487ce826b2924050c10b01260bb456b8039026a0b4c29c80f500b6204c2e282cf058a028430b81f303ce2a4a050c0930072042c167829f058a16e41768ad71026192c3a287190b8a04d4169853903721dc40d980a100b2007c7848e4d0afe165c16c8ad5043613e429a87a303ce07a45528a5503322902167c10b00b60164167831d0baa0ba2167c09302160bb456b803901ea204c32587490d6a1d1438c873f0d32171409a82d30a72016c02c861706920a0413d81f318da079c51f8a9302aa0b3c24c85c1088600e45e887b7052e0bdc551820107a6205a24cc2b5007213cc29a842713ce2f444f287b685a700e40de880f036603d402d80590ade14842de85b510260ba42a185c5153104d6049810b05da00e456b88130c961cfc3428d9917a21eda085c039026a1e3c085881b05a600e4009801f0ffe3c4404985e10072017402d80590a9e203c40981bd03ae30cc7758bb687af11fc20a42e5852a19ba09ac09300ba0bc424c8c8c82171904049c1350216027c0498059091e064408b413582161254085805d0269042e07a810b1e522b5c172848d0072017402c811708f61ffc25f817f082a2ecc23a8c1685cb01642458116821705ec01c810b0f1e1e2c1eb848b19fd042e085837f00b601641728cff0916116a085c0f51e522b5c01c805b00b2199c16f82e5063a1ecc0bd810b101e1ffc3ef848d1cb60a223efc17b1dc2038c1a486ad06071a14181410b81ea3ca433387b302f6016402d82df063a0b9456b80390ffe042c1eb847b1cb9042e0858ed48f67016455b811709161164246817f1829199e02c8667022e00e43c7817b00b204543c5c0e31e522b5c2e480f500b60a545658d7f1509199e04f80930cce122c0c846679e522b5c01c878f0b9211ec2ee873f0d0a070455b463b8cce314a249c191022111be02d8ab281eb1fcc07a805d00b6124c31d846f0ebf314c61886678a62316a237c7df08de1544797463b8026007c3ef89a908df11bc2eb8da501ea124c02e805b0ebd124e23785c50fbe03d402d805909261e2c16f863b17a217f43d987e30fda199c071848f02291fb6237847b08fe13ac246463b9b4211ba249c7df08de03d402d8a2f03ae15442cb8f131e3511be23787de81eb124c3ef8a65009e34c43fc87f30c960bc439f8bd10d0a1ecc6cd8d9901c603d4797449394ca1f7c3f984930c761fe42a887ed05e23cbc5e88257052e1eca532c48f0fbd11be3fc846f1a91298e0f98a9c89271f7c2aa84930c75048e38487111b1e19fc3468122862317041888e628c7f18fc4ee854b134118fe2a2853f133d0efe1df8af919a233521dfc63f077e2bb2512c397144929862a784911cc903d624780f485cf0b9c1614a37863e3134759864a945b02c47338d5c942328445ba4a29945204ec09c8b849453000c09b8b3e944f157464e4a11966e050409b8b2893ff2d9c0a08c1c93cf019c546400d89b600324d4c5510399218667484608563171c15848458b8211462298451005d20a620e8440904313c40b684ea86f30de4302420b8a0a082c2b9407180e228423abc0670ead1f1623580cc801b105c05e800d1bbd1b9e27a81bd0dcd140e28185050b0d1ea62aa8f068f273b042ec476382520bea3afccc30f26320a3aec60118e6180a3adc069049e360a3a1c06900ca2d6a39dc59f081e030c39c420d841a14ba0eec57d04fa06ec0ee4739881e08f4205473399b622fc2bd89de8e5324b44d081bd13c614fc57446fb8492090c209851d0b3d1bc624a88608dcf14fc28a46d38492104a362ced50b76212a361c47d088a130c37346bf841614140d846a9891e03da352c58b0bfd0b2616483488d4705fc090861a8d0311dc75a87c48ce33b1c6a084768c370c7c30d84768cdf1724565466796c6366a332c4bd1311197e756824a8cbb180c381864f89823af2325c5c50a86176a115c22b069118b6100862c8c9306f475f46438242335c6cd42f98f520be2320c5d705e118ee02e83eb0fbd18de0bd8e9c8c6b17b418f83728c5b09dc12541f583ea34b4096461582fe1eea308cdeb05d1182e08d88288b1f03647c44589891e0eb22c3c0e901d600ba005c0bd00150efe1df8ae28b0b0ff47a645838b8a279a2b7c1f31541127e0c68d36814b029424f456b897e38fa2b4c1ed1d4514ae20f8a668a5302bc6ad44b180ca2cb2098c5c5026112862be8a06893f0cbc614449d89a22f1a0b0c4b102c1117e0248d4c819b056c066443389621c7a137c26f0ada3922172c5b705c9)) (q (ReplayFast.packedGroup 6 0x12f409084451caa266c67a820109e613e41e9899c8fe7048464347ed932610544c0412d8baa04b430145b3948616ca3f1c20319991f7e17a830c8e3b046c09087b713211c26384871d19991f6625f84bd132601644c542e3897a07bc4c8831705c51f3e78e80aa85b3016c16c8da28f97111440247b98126249c4c088e7131613ac222831f097a048426082f88127112c049479d897e1e723dbc44b10690386070819f005d1ece56683408f5f025c67d47a39bc219023c9c4cd0c051e3e3018b970c011e2e49686f10e551dc61bf89d50ef9146622e845b01c60b341bf851884bf016c474825f11c11d764ca847f13051bc60df889e8dbf17442c58bed062e39345ce833b09a6026471e86668027004c4304071802601c2351c01310891146009845088bf004c22f469380261d722c3c0130b0d19be00986f086df004c1b742d580260b52143c013050d05460098150834f004c0d3400980260022336c0130f5d199e0098af48653004c19441838026060a32bc0131de519060098ed28be3004c72f45e7802631ca2c6c0131bdd15be0098b948a4f004c74d450f8026287a286c01310c9141e0098e348a07004c68144ed8026349a270c0131a0902ae00980aa805f004c01744a3802633a224fc9a1155e23b2229c4c308290c9625f87351a52278a136c1bd165504b60b8812d08a607d2054c0130b162fb420080a9026a0c9455c41358b1610040fb8ab1043216d41368e4c8153004c0548099014e04d224cc58b1bda17fc18e85d5149a239a246ca3113010bbe1778c6e88df17446864403837a13d414a8bb515290fae27a829d0b9a075c29f8d2f18921b7a1b2c9950d4623a21abc0131bc21334432859d0b160d5c72f4355974e278a1a7c57d1df90a2e1458c12865f143c2868aa88437086c77b826d0c01006e27584f11a3e0304782873900361c7a186c57d0af2227217ac58b1b8d0b8e62e889485b3171c4c042d3802620ec09587d108020c3c14385751a0601e4207417d873a3c04230411382fe01760de868680b7044c2258ebb00b60174169817d01e3004c41d812b01e105f6089844b02fa33aa169c11302fa112c0cf42cf9a8a3af418e84c11bd90b1627e83d280bb05f4089844b1dc23904248847b00ba016c2f4895b134626144cb82890e8e1c0c75e82a989821d8a0bec1130896016c071817d0ba212442f1845b06fe0aa429c85f10bd216ac2f782af0d1234a438782090a9e2672154c0130ba2112c75d85030802170415484b88583004c6f9417d822605f40f7c4c91cb105f600981131d76038c0be85030896016c0f784b9061215da0f7c01300b6044c75d80e302fa140c0f742a9861a39320f7c4050b0e084c1e9417d8be217a42f789a3132e261423f866c826b100c17a4113826a05f43578b31022505f60be85390bd604d402d85ab0b421d0434985db132234e418e8337131a34ec47141138bd6044c4c4805d12a6078e0bf834c82fb166409ac5eb0bd2162c4c741138bd617a44c7858b026a16d42f585e9131e016c08982110ae5044e00981e30bd620240898605099a02ac0568135075e17a44c785b5131a175447184d500ba254c403880307a616746718e9b03ae27e44f989eb13e227d4213817d04c22f6a089c5eb026a01744a985d11322168408941e38bd617a44c7805b026a16d432b805d01320a442c641358bd601744a985e9131e016c2d585a10b16393418e8337131a238c0eb859d057e09dc7074113863a311c2ce40a382c215c202ec31500b717b42f5892300b6249402e817b1d9d016e2f680a3125a24a42a185ed0bd224ac02d8915014624b4490847f125208dc463805d0be216ac2d085a90bb21d1439e87470e321a3c38181d7197a0afc13084e102ae38ba051c5ed00b624542f4892b046e231c2c585d11e0e34e40518929065e075c0f189f70bc227ba051c47b1ac1017600985eb0bda248c02d89150bd224ac02e892d0ba20b8c3dc858b1c9a3b4c04fc28f0b3901762f685e9125617ac491858b00ba16d4558405d802617b42f4892b00b624542f589231242162c3dc8e4d07ee17fc1988d2700ba14e4293405d8bd617b449185f10b421304264892508fe2bba02dc09f0bda017402d892c813f004c2f585ed1246112c02e892d0ba21ee4492809f0d5a1bfc24885e71cd239040bf8109178603a42c3834d08be359c13b81e4813f17ac2f6892300ba24b434286ff0922231c0e08e4080bb17ac2f689230be217bc225805d0cda11ec490847f124a024e264883509da2bea02ec5eb0bda248c0718ee51c822484492847b05121d1c381864f0bd617b4491844b0bd21f44495405b8bd617b4491805989921082027c01300da00bc67480398712116a009c09300260bbc0498013058a013c6b1402186ca0e0a00fc0e3159500760d98a568027004c56b80130582004c2e3801d0126016c167849f05d6038c01c82d30f1e0a54565853903dd00760098093007200745f1878e803b1234144873f0d0a00e423f80131d8e295c07181b3037a3d3c407401380b2004c00f801d14920734237848f05b2045a00ec3eb026a024c010801f009e123c2a8805d003a141c1a78e4c80bb024c051809f00b2044a00ec093009e0bac247805d003a007c18a82a90b82115c1f34113822639041aa8f1e87d7024c02d82d303dd0b661ae809283df) (ReplayFast.packedGroup 6 0xdee216837a84d702d413542598aa2096216bc2d70b1d20162268cea874b17b41d240bb81763de2013c159004d200e2f68d0a8fff15f466947f995fe12c23b8c31f110902c62ef873f0d0a1c2c2f484f70ee202c23f9c5ad11f91cd625f89d08e1b12f447d45a3897a2592049c09316ed144639a8da30e1a168c2e385c90a2223c23f6c4bf127d1f7e0c481108fb3046c0a547cf81c6376a3dccd431165180e25f890087970f2c29c83e5891e0f920bac17702ea180a3c9c5c90b8a242225bc129096d1cde2e287368f230e3c6778b9b07d11e2e3c588750af221e23c5c57b0afa242a1f2c38f19de39ac1f2474f91d615ec43747378b8e172447943cb8cbe04d21e3c203024229621dcc3c707722b6c1e58ae68e5303f408847278af63a3a292c3970a491c7619e85d50a92122c0a843318cbe0cc2378cbd71bfa17fa16cc2d9099613aa1c8c39108250cf619e85931e110f9668a83e48dbf13f4730426386ba13ba10bc21704c628e2195c2eb065603ee07d82de8d030e5c7368ed48cbf378429c86439d420e5c512851f0c6f14042c3426584ca3a122d9c099014e06422a4c5d5067e1e4a217c57f1e110f0e29c8f0686630cc409a8337167a3c2421a8539091e0f0a198c42f026a1254198442f96d2162c2c885490c6e150c4ed842f0a8625cc2ea8de10a72167c13b85b30be615ec45d850d067e05fc30187ed136116ce7ac8946825b17b4096442f8c860cac5b48135085e16ca0afc15f01dd190e5b48539026a167c6f0864309da10be2178cee8c870bac09a848f01f6057c34a46378a86273a09ac5490a9a04d210cc2190ae916ce6f0853909da167a29dca47132d146625f8f2c8977112c2e044a58a1a167a24fc33d01551266229845d08b60e242c34453889a128c2c3839908c510de20784b300f211421f5cef108b90cc66f0853906610d9669984f0866313ac16a84f0861b3bbc21a89fc85d312ec22942e3897a190a16cc49510421f3a096c5e9129101660968d6500b10b3672683310b16027c1a8866680b304b437f805882270a7c0bb817301120ba202cc12d05b2044c18b8059089612445fb8e410a72038c166851912ae239c53c899285b304b42488bf70a72044c16c83650dbe0fac18682e3097e016c15c43eb85b2044c1b2812d0dbe016c4ab88990fb2264c4ce827d02fe15ec45b4365825a12445fb8539022617440988bed10221e44664881885c72394664899685b30c5c089c31b025a0b640898ebb0ba20fdc12f850d089602a42c281f5097212447348e41081203a42c3845f0cbd097e2688a3502e216b2089c6ff082a0b8c12f829d06ca254c4c4831f02250d961f5836484bf238c470829713c61114346825e85c70b8c463442189a608121b2c36512b10fae090805b0d020fac2228950882b0164192c35708410be62c5835717390b8e02d8921124624a4222840285b304b44ab892713360b644c9817f13020b8c37f88e685c7172c14b831f03ae0b2216cc12d09121bfc3dc412d825a0c5416c899f025a24b41718999064a227c2be86f105f2268c27b81230c7e144a17cc4bf125a08dc05488ed132204844c384c3088a105418e82f885c70b64496899f103a04b41718319130e23b444f829d0afa1c743788437134213d420a89910896132433a8ded0d363c644d14415934213d414e85cf00b611146978415098237b44d1443786320c743c542d9825a0c5416c8437064a1f7a246c3ef076110de77e82d8882b13dc10185b285c717547778edb099a13b448f42d985b20b8a192c31902590b66096831905b10b8e4938811025a016c1718993097e1d3c69a83251316112c20a8cf311cd10562ea8eef05d60fdc26884ed03050c960cd898085c704b4144c18d175904b6096899f05120b8c2be8317113d0b8e144812d133e016c1718999097e17d439b868d0e1e0c5c44f86f1172623b42ea83371e1239342bf89a31602300450d42e3903a016c0f7848b05c6261c4c8813101c611142ea849e85c7122c77085b702610a26096899f00b624b41448999052e0b8c2bc89a3015226444c384450336268437984f50e4d0b8e496805b064a2662144c12d133e122c0498729086e1f7a098c821026104b60968289062e1f7c0968289062e0b6644c857b05ea2672144cefd0512016c2464289825a0a240f782d905c612f44c642e38916208418b805b1136205466785b702610b6602d853b0b8a0b8c6d1428983de262c25e82d9026b150c4cd41319a0e0542096c12d12ae3bf42bc82f512b504b609684990afa1294144830d10fa225c09a8297112a224c23f844511360cbc09842898af217cc31b87f3015226144cb8a47051205fc3a48ae1082a1ad447584c1072a35123f9c5790ff2263c4c287f3132d1fe63fc8995131a1fcc4c147f996961cfc3a486990d6a2bdc2da8e4d063a35144f2812113111fb626083d68c6f2494495817f0152248c490845388fe114a252c12d09321f7c2458093086f378421b44999dfa04b221bc2f506de0d5e2658356825b1fe418d85f3086e264c0bf8927130211fc3f6845315c213044c588e7093204b42d644378be6249c24589810126262c09084450ffe038c6cd86830d1634d432c84a50c6e10da3ffc48b1dc216dc76d835709d51fe602d87f9091b264c25f848c8ff3249c14b805b0916260404985c71316))))) (q (q (q (ReplayFast.packedGroup 6 0x5960b28a6a805700ac2028bc8881b0304206428185023b8a211c5010a450f5e671882d0a5d0efe5488c79078231f21dcc5730aea01cc16043a387463ccc54481ed18950e8e6388a6318710dde5448c630782317a0c7c18f0be10cd662983c118ad05960b28c1a85030cd40f68280866b32545138ca085d30ba454d83bd152d0ba61e283d519110b1e54e8c8b07823242154c7371ca109ee01980310005088e1dc83be8383108c0e084dd159107166fd8e991739070678b83b5158505961e68c14829f2f142ed4045808a3d3a0a2c35709dd01165b883971cea104c0228013038601f404c84071a3902fe2a485d51bc20cf40a840938b8a171c4b0403f8b8e088a008c011007e1eb40498011007e2374482817f07960e5c11488f5036611fc17481450f9e23f2049c011007e242c008803f120a23741e58c5d012611fc47a409382fe12fc3d387ab0796177c77f873f0e8e1d2432987030d6a139c75e834d083602fc260816504a618cc314809301ce1d4c47a856b05d2046c3f9403f8bae053c24581c104f600fc1e5801111e2171c2ed873f0d0a053c3868ee501c60acc768827b038a053a13dcf4b007f00441e5814f091617a401f85790f16071600887a10b4500fe54f80e3007e118a0a7c1c5029e004413d847b072e12fc73484bd11f109ee0e2814f079600441cb8229036612fc0a284bd01c6376c47c422996e23d3c42580e901d60ca2104cd99119107160a780110796205c23d84bf0c0612f422488f8829f00440a781c508f6337c2a88680838b00440a78b71072e17a41e58a330af608240e2887284130f2c00885df0e8e1c0c39e86e10e8a1c6439f86850bd2053c519857b072e0824438886d0ed227542e3827b10ee1d443a7817f05363af427c83a3177a0e8412a84e7098e11e421c860e84130f2c5b88397038b070c0e280e301d203ac1948dad109507160e286ca829f00442f483cb029e0824480857915d6368a104c47f090608242bc88f0841317a402c86a901c62a7a0a7c0110bd20f2c519857911b2240447885d70b8e05fc3a882e904ee23ec09ec3ed123d024e2ef873f0ca6051401d814e807f0dfc2884011802217241e5803e802317241e58093052a2b2c071801109163b9400d40118022024c09e820907961724798855b117a1cd44e8817f0ea208a416389b3198a0aa41eb42098b920f2c2ed873f0d0a1cf43478770827b00444ba80110126223c1e58c5c8127024c14a85c907960bac23d8acb066a295a049c0110aba17241e585db0e7e1a6438582951596038c3a08f310d52182c2458ee51dc2118c221837f01261cc418b8059027a082428589b3129212041bb413d897a04f423b893a8c170a542e483cb0bb61cfc34c868515960c5c02c89af06ee06744a4455d92ea156e2e483cb0bb61cfc28cc6850339024e18b809284130f2c2888209198913ee7a78471872e070c0e2c1c50025114e25e89bc872315ec77341c185d60e5c17881c108c50c86241848113590a065638ad10aba2a9a13dce6104b214046bc83908383206420941499d7a182c0a441b58b5a1d4c3ec4199888a2ed2008c3cb0022172401fc5db0e7e1a1476380e310263cc2008c5c90796176c39f86850bae0bc401f8199036a17241e585db0e7e1a140088bd30f7106662eb82f10b920f2c2ed873f0d0a06d401f85c903320f2c2ed87470e061cfc13d81c11e623cb426c8ebd114613042618763115909ee2f485c90af2337428c82c6838317242ed873d0d1e1cfc3428f3103820c7c30b41c197a6220a01fc5d705e217241e585db0e7e1a1401f81b58382156a01fc3cb007e11ec10f8452807f00fc058c48b06ae13aa01fc199016217241e585db0e7a1a3c39f8685007e185c18f8317126500fe2e483cb0bb61cf4347873f0d0a00fc30b831f062e24fa01fc5c90bb61cfc3428ec71e6200fc39e868f052a27a43a486b50e8e1c0c32985e905361d446a28ebd1c8609ec14081e7036a0c8426282c31ae611c427d861281630f2c058477d863e11dc09b8f2488a700441b4c3690f0226aa1b4c48100b10bae5b881c308a63b520ccc3cb05d606642e485db0e7e122c3428369171d18fe5cd83e68b470d5c1b7455b8916117408c8115089e061407e419985d60f2c31f85c90bb61cfc34b848b0bd20b940718ee508ba118c221837f185a257c4ab89650b461204746877d0ab60664275463f8b920f2c2ed873f0d0a070435444d98bd218fa175c80905d60f2c2e489550bb2204439f42eb87962554058895f12ae17242ec873f0d0a2e3c3a287190bd225cc17584f907420dfc29b81e909b120666b68d9514b52026247821f87da1a5467785b7089a1c7c10f4017802e03f235ec38f101111267208e6901c60dfc527436983661b120dbc4bd134900462e485db0e7e1a147638f31007e1cf4347829513d207442f4857909ee38dc61681b7058e1cc414d84bd06d2183400884490d7a12041c147718796185c5e98770902f180c27b8579037a288a30bc5c9171e185c0f38ba8902b1c7c094481383663d3a408c685171e0cd4763480f87762b3a175c2eb12e52026766840b1eba280a175c4f905d518fe2bd8704874713e42c083a30a650cd60d980e31e9d0bae39f86850e7a27545da418385d6060a089c33502250d5e2648356826b04d431f4807817e20a22c7c5c5146d) (q (ReplayFast.packedGroup 6 0xf1461542e9984a29c41ea8c26858f0ba4163426184c210a435383268ac306f4243c1b9117d0ca62fa8c0d1b450b9e14a81d705ce2f4a0c7c1d717a609f46cf405b80b625440c788e113fa15fc4c18237130a13e418c831511262484177c57b0ac1063e17789870652224c0c7898285df0dec4c0805b12a2153c177432980b60c644a8405b86f62604400832900b6224c24389870a9e190a243c37b1302260c325873f0d0a011418b80e3090d140623d80be80b70ca44c2805b124203e613e822e80b7016c194837b1302200438e80f880b70ca44c2857b06f626041a1805b0022261c2e8854f170625fc0bf879c890f366c49043298b160dec4c0852f0402260c5c689870652248414b864b0b1e1cfc47086991e063c22194c37b13022e344c3852f1306083410988930652063c470437b8a120162117c1b9045d0dde1bb8a8707aa0ef45414169890e0e3c34a84f10d7a03dc20985bf09d62084280840b06360304124824109460dec0b486be8197032c322427b84f6018242dc56f0625214e18d8a7d0625211674b859a906b17842cf481d837a06e44454251905a094240dc8b302fe222a3dfcf0b0b3107b640d891111da151447b83a106320bc465c85570f7e090c3b08c9b18f207b456247bf9ea223b447b831905e224441d087bf103734246b5840a8f7f314c3df876518f11efe0f48ac48f5b0ed468c83d88683025c04a8340884b153c02c43b5882e1d2a1adc3b51e79003e31e8d7508ea1094007835a873f00dc0308f27016a302a050c0a1073e1efc0f387ad08da28fa3dfca8308da28f21cfc39f03e607b479c416b82d605b451a40a18f7e11b45dc80a11481094669c82511739205e1338d388feb0ef455d47bf8f5a3112371c271105a34e225dca2109760f04371477d80a2015c56247779bf63a642ff439d873a31423bacd8b0565147e3bb845c848b0e5c1148245082512ee5148bdd14522cd45be44ad8b76292c25143eb8baa162c72682c50bfe1fd419f83371ba210b425684d28653175472682c5066e3482103c44b1cd20fac1c6858d065105f61038d6b0a3d00ae22584fd097600ac0be858c839f073c3df8c9287170e2c1cd858c8ebb11ec0a446fd9432359a1d2c6fd0fcd0b7e26083a4818f01ec063415f8ba6057c16f4753861a134c7774405837e14f42024123837e048a1b2c5d506c91cde786845a8e5f11f430a470d826e36ba10cc3fb0431125624a851086430c843ae460b87de0dfc51640fb867e03ea1b2c33714010d2e2258323899e3b72167c2cf08bd0b4e1918573042600ba167c02d14bd0a1e0d38f4481eb03d429c881d1e0e00420ccc1bf102d03d61678317103a0044167828705a6207400880a90e6e162c0cc80f50ea10b4e40e801101520a1c39b858b0332176c39f86970d0a06743a988d483331cdc40e80111b6e0b4c2ed8acb0e7e1cf434c834b0efa24dc49889410bd606621a5c8cb120623bc27a884e85a7182c7a4891911ae258c4b7895d024213d4222872f1a5e1bdc26084a907de35f2143c14506ae37b47498c12824f37842008d1b081e011c03d82470482167415b8287024e069a167c81d00220d940548c5d05a60b3c1a585da85a7162c677850b0b3a0fec0618d710e190b3e2848059059e120c3ba42cf903a004405482cf0bd60b4a167c7490d6a1d1c38188ab059e2222169c7490d6a1d1c381873d103a0044054881b059e21b4444888d110e0a5427a863681532fb42c580a9156216ec2da82d31c990d9640e80110b1616745f685091052125471e83649053162c413859886cb13c41b2850f0b6a1802413c5d70aad207640e882587860f2a246c48d15810d2e2e385c9069621c240ec81d0af23bf240ec3191039042e0858058903b207462e8879037a3cc240ec5d70a120b342c585b715a6371a40dc8b510e622840cc88aa869706fc2be834a903315e43824817897a12fc455412382462b62168c4c107290a9615282d08d8f11fc16746c3866e20420ccc4f5033116866ed8936889b2a7c2d085ab15950b4628282d08057112c015437b8b760dea01cc44d0071038640280e086df37841b741519042054221bc091086d013e021804e8c6f17ac36142b18af20ac227fc0bd0d8d0b365f682cc886b056c4f3418983120d821ceca810776314a194c5c10c6e117207cc5d5053e01bc19b8b3d1e12044c21a84d3089603e425d8abd065213fc1ce88128a7726bc29d48138b0e376a408c58b1e1120261cf87ad1505063e5e98d590c95061e0c3818e8fe706140c581a68d4706e479843659c8e0d921f4c5391cae0f2a111c22307d20162194c3290d450916122807b0ccd1f3e68985fe893f0cfc24f47b99a123c2c2ba47ad873e29bc54b47098e122b623d5c36b1d1614aa14ec29d1e1d086e756821a8f4f0fbc6fc478181c60112233c46705851dc60bf861a8ea7234c0cd88c4808b36a4022474f93a605fc4bb41ab83c2338c0d583d28c9f39042d6847b0c9d1c367438ed68d97128c77046818a72382c1e54453897e114a31fc4bf13b1185e25f88b88c1f12fc4e944058742101216cc49505b1112622489de8c1717ac2f689168b4717b42f4894e8ad701cc04887388abb171c2e289b08ab713d429a45118c7e102a285c38f082514060258043082513766f28a5a8893252c10188be880b13d42998e730a25) (ReplayFast.packedGroup 6 0xf24030803308b22e2a1e4cc7d011e093e63c8419071602b46df4161952231e41c580ad006e018430e86250c421b7463e80c1180e030c635841900ae0e2c05687d3088231ec26a816117ca019c0a980bb00ab015463a85fd1909023e006808f049e0dae5a780c314fd093e1c58c7d015a2a441278b9b04df1f4c63d424f804e1b620f9cb9b18f5023e1f08dfa801b31f404c8c81001a136c26b8c0718fe03145488c6b011e31e42b483e1075d023e640808f18f6025404b809918fa136c6038507169e2a440628c6b083607cc10e8227044230c4634826f1c9232142ac82550e9a372c36d41f3812a025c04c8c7d09b6301c2838b4f1522106c1c580ad16fe1cb2047cc7d09b6301c0628c6b012a025c04c8507169e2a4420d838b06d6023c396862b0c4e360435b878709860fc2047cc7d071602b404b821d044e08846188c691c92156421e400d990200341f58b4e804f0e2c3108528801b023c63c805719020e2c63e80c3018231ac603802718f601ac0068c8504aa13fa006cc7b06d6030460380c318d62a4402b8c7d19020e2c2bf800d079231da006c037076a1b6436b800d1afe07cc35d86cf049e0e143848f82879331ec03580c1180e030c635805718fa0e2c1e481f118d10f2602380c3012e2acc11f8e490396147470e402798fa106c1c580ad088203046038a9118fa0e2c0568451004d023e640808f079231ec2128b4f08a3030c6358255049e3214634807b04de2aca212cc8107d72a4463e841b071602b4708838b0a510f2663e841b07160adc36c86d70c421aec36783c918d6030c166c2cd169d0f2612a824f15223a8c642838b18fa14e40408c77006e0d9c7c1838503e61c2215bc38b18fa02b421d408f98fa320420d808f169e030c0608c6b056e2a446038c7d071602b4013c0510db21b5431080270002018215bc38b1ec631f2047cc7d1902106c1c580ad00ca023c5e0805302c633da047c06518fa320420d80ad0132025c04883eb180e19ac548805107921d5c0478be518ea035c548803118d60e2c05685290c3e18a415b43eb80ca31f4640841b0792009c0288a9087930e2c63e80ad1bbd0e2e63e809907660e2c63f83c9077a31dc6c88c7887a32e2c1e2c37918f50e2e1df8099071638c463b438b98fa0df61e68a9086f304e45f280d10c110bde50e8be480772de401d821d044230c41378c6885eb17f463a42cd8a522a4215bc07704423a7c63442898ba22e74701860084eb1b5431c4235981220fa0aec27d037217cc39f87490cee1a140ae8234848b17cc1be42038ba636ea0aec2b30d6a05046d5415180d61eaa09fc4b902673c34228412387f6103a07dc15702ba2f6207cc01112fa244c18f894e81b7036c07c83171299037e06f80db81b612fc09189d681b7036c4bd88c101f636ac0bf8d2b13ad03ee46081b90d5a1a145228bd3056616ac48880e3184627741cb80451c5a0faa07cc0db12f603ec488831f01f2275c0bf87710692046c09086ad0d66272c34287031b36038c32740f981be03e2091c4bd03de272a07dc0f901f612fc09140fb8266278407c8867067a04fc2bc89dd05d601141228229021a3aac07d413f81b603e406f89d7052e25ec2f68d3f07a2038c18e8b330d5213044dc872f134104ce408831d0baa03e406d897b01be162c4eb85ff02fe13041a4822b0d5a1acc09086850e06272c6cd8ebd01c610fa07cc13313ba357c6cc86890cf61c3c460857d01b625ec07c87ff13c208041e984f30786144a099c8c1052e036c4bd80f9148a2784341858b058a363c1008dd719ca0c7478489108247275c06fc31701be0c7406d897b129a0c7c48883571665037e0918867062e253406f8275027e1a0c6cd80e309163b842db81508247037c0918317129a04fc3418d9b01c626e474c848b1dca3b844e58443089e12f4090813313ca2fcc5fa869f08d23bd209fcd8f13ca046c09087b71395048e09189dd1bd205ec18b894d01b625ec0de8d968247219c2a8866e81bf16741428317129a036c4bd886701be14342a484cd122218142ff81710b6e12d44e581211dd219c206fc0a709960de206dc31911820c544a680db00ea142c06f89dd027e278409a8122827f037c06d80750a160bd206fc0db00ea0e5c20940db862a253414489d7097e230406f8911027e277411489b903662f4c06d868913c219ec2bd8d22827f0c544a6828913ae230406f8911027e272c090820313c20b342c589b90b6a15cc6d782010dea19ec250420384060a7472984a0827f23042be813f015227820f8c24f09fd04fe4608203052a112c27b8d5f0cea1a6c390848d0539037e18c8315129a0a5c1c589dd027e23046af857d1b321a0c6c780df0402285452c82f70236048418e89cb107616dc2df8ab481bf04fc18a894d078a272c0f882b701be100408d8e230b7a16d42ba872b063a18421e2c315129a12f4401438b86320e2a06dc397011a036c0d989cb1b320484222868314b234d410087a709510e2e18a813f1182253443381b91c4a1a0c6c783c504023ac452c8dd7023604844e580db10760e2c2db831d15690f164608e250d0634d427e8df901be0fbc4e584bd024226fc254413f93c204fc18c88c0827f0c544a6857b040606e44018a591b3204fc6f84327884a2fda050c0a107450ba6174832714ea0ef453b43278782))) (q (q (ReplayFast.packedGroup 6 0x8463f83bd002a13546c086210f0e11a42368c8117822a4407f8529180e01245a74005952231f40028b4f004e002e0108c7f07aa14a431286dd0c3e18a4057801509aa10ec20d841d082e32046428c7b143a01cc01d8be518d604e40058c06800b008463f80010c9a102463e8c7b082e2a4405c83d5009a1b6436b86210d9e3adc0308c31000a362411f83f314fe0204140402786da008463f80c9019e03445e08be502b6014c5a78035004e03cc32386dd1522013663e802118fe005426a80b907aa013201ac3df190600d46e14053819e2f040688be502b6019c029802306da008463f800100aa0ecc5488c7d015e14a430e81390c7a301c3e28c8102da10c451580ab190a09347024055819e2f040688be502b603240108c7f004e03cc6878623152214a41ea8c7c80a30924326403d802a135401e404d8812076c63d4049817a0004036864d081231ec035841708761b6436b86210d9e05bc75b800518620fcc6c4823f1dc631ac281827518e900f679386250dba1d2a01acd8903d500560718c7d004231fc01a803d18f201245e0804d152202e400a836d00a2045c0bd8027090a1ba4375863d0c4603342948eb71476051a013c46b004d014601e8c79002a0db463e802118fe00d426b80279bea320200aca9118fa008463f8035007a31e463b8e69004e3c9c31286dd076a0052024c02118fe31f4024804d87aa2a42024c02118fe31f401a803d18f2013464084d71a120122026cdf71cd23442024cc7b19020bec4c48aab0f2900f60108c7f18fa0ef401a80e300b611a4236846519022f0407f81771bfe301c26f880d007a01642ea8206807b26241b282e3124900d60108c7f18fa0e3c63b8e6907ce2a4479386250dba009c1da81f28063106c26b8be6804f137c26b8c071a2e3202010c48f18fa116463b837d152200dc793861f0d7200841c18c7906ce00566848c7a8013002430f400d802a0b3a005c41d083632142f38c8080131ae4010400183962d3c54880c318d60024640800b180e31f41c5800d18d2000411f8ab2801b014403481f08003072c5a78a9100a2030c63580091902002c603815918fa136c20d80010b7a16e42df80ad012e06b410a831106162f9463a8067068a35ba005c099012a025c28380c5169e31ac0058b8b004e003409d8be4804f009c3158095012e02642838b4f152200c40568076804f025404b80990a0e2d3c0138a908017025404b80990a0e2d3c5488031018a00042dc85bf071631f404880d3001600d40d1845f06c629fc0e681c70a12147410e8c77007a18bc1c24035818a2aca005c0c500922aca004c00918ee0e2c01a8a91073e189436e86230cc20004603800b18fa02b40268b4f018631ac02a8d1309aa201c0c08c85068a0bd202ac04d169e00d40048c7702c20e2c548839f0c3a1adc63e849b07b231ec1ba85891cd101360048c77071600d4548839f0c3a1adc603800118fa025409c80bb17ca31ec06e812f09360f62004c0091521002e0ab815518ea0b5c5e04009806a301c63e8099012a01345e0800918fe137c02a8c7906da0eac1ef800b0c4a1b740478c7b017610245a740bb82820de2047cc7d082e0ada02ac46d04d5002601a8c07009a2f040aa8051000231f40568a0b18f210641e880c3008e31ac05d86210eb631a40d6805500d6019c63d8be501ba002202ac035180e282c63c83d1018631ac028804d1782055463e8419008e02ec310808f00a902ee0008ab30016068c73f408f806a301c5058c7907a2030c6358c7d083201441c580bb0c3a2acc00583e30a3a0162026c051006a301c000838b18fa02b404a82d701b203f463a82a1009a2e2c08c80331416018463c861d08320f44061800918d631ec03580ba809b000404a80d901fa0e2c048804b0b1a0e1c1c68058806b00d463b80910132025c2938c6b012a141c0268b4e806b024404c80970a4e31ac04a8507169e2a4400085b90b7e0e2c056803517ca2de409d821d044e2e2c61880d30092117c6de83630a123cd201ac095012e02642838b4f0122149c6358a9107162de4006c0010b7a16e42df8097043a08841888c6880172a441c5852906d500061e28c77011e31fc54881cb169e03046038c7d09be030c6358051001a0e2c056809501220f2463c8419049e321412a880700162f9c36a8bc1000200cc01a80bb0d9a198c5c58c3118ea054c06782dd17ca0dc422f84af0115093e63e83c918f210640e58b4f011e31fc54880c1180e030c635800d0716093c0b7800105ea09d602880bb04e9093e63e824f07930f1463b81cb169e030c04c836d07560f7c53f43c5811e31fc54881cb169e03046038c7d09be00341c58161073e189436e83b518f60dd46fe41cb839631dc0488099001a025c1e28c070a4e31ac548808f18fe0e2c63e852916f21874312821d044e088435b86dd186231a43aa8e49190a15642b68f8318f5072e0488099001a025c1e28c070a4e31ac026ca9107162de410e8227044230c4634804d039614742b443c5952200c40478c7f001a0e2c63e84df02de189436e838b18fa02b404a814108762e2c20b83c486f30de45c5408f87922d3c0478c79152231f420c838b015a36fc29443d1969e2a4463e8419071602b401386d10db210ec26a8d13093602540a0852b07a10f26047800d071602b4548816118ee) (ReplayFast.packedGroup 6 0x1b44a289311282151c2e385d90e8a1c64364873f0e1613d41d085150b0607a41ed407786061cfa036c93f0dfe01b2038c071128a150c46581d705e200447988001037a0f5c49f4071928a150c46583190d462202030c071127e25042488bf70aaa0182038c9411196153c2a9892502fa24c41d08e2706a501b6036853f128101b64658cc9128603d44a289410f5201864928545119617340eb8db7037a095c4a285190d221c5415f8c030ab5015e0de89c88083010443d401d803a212a02ac0051029014e2c885f109a2195a027c9a3074226ea025c01101f21cac4a7400b8996133427640098012002c27781451d9e347401ec2830e3d002e005803d0a3a1d64209404989f20bba01ec03d1746167c274800b0486098c699403d801613ac16a859f06ba090c04e400b8016153c24b8e64806f001418d400b831a06140c58009007a01242cc85511bf6012c78480110eca0bc406f8001006e002a025c18b030a00f4024859d031a0d5c74340499bc217c201ec18d06de00267a38009007a1fcc2ce403d89fa2bdc004835d09fa39e46994009982613f400482471b12030c291839b00f9002627e8e791e8e048c004890f0155002627784f10826282c60984fd1cc202b4146828f058a162c7838b8d0a3a3ac42c5855906361b0c184830105e200243be8b3b16ca040407d825d007a3c543fc84270a623b1201ec25d19822f3465d8bf108320aec21a403b908a14ba00bc079082500160548763002e0c5c0e4800508161474360859e800b012400b831703920c540548d6908663d7401e851b0a9e001414f8b6c800b00443b082f101b600ec0eb8004807b00f4536885280930c5c00b81c9015235a4024804b086604a2025c0a9099212da024c73b0a3a102a01ec1a1042d00ee00888df122621ec483827d02fe1364453403783d218ea00bc229007a07dc01d83fd025210cc7ae80170eca30dc1998036802f00f40fb803b02520c547ae8317002e013c008856109922e6c0238bcf0922016467e845d02120ba200bc03d03ee00ec09483fd08663d5c00b803d03ee00ec09483fd08660c5418b856b082601242fe885b0726012c02982d51421014e02982f117be2d0c09d8b8680a702042cb805906ee17845594049802e104c01e81f7007604a41fe8433062a12747ae83f9062e15ac2ce85990092031402685fb05fe17046ea805309ba1164692872880a70bc46a385e106ee0162024c0ab1d0e30846834017893a00f40fb803b02520ff42198317009e0124029859d0186005c03e40538bfa0a9c189404f807600f40fb812907fa10cc7ab4049862e00f40fb803b093a04a41fe8433062a15ac02480c31d0e13842cb804d975e0c4a024c317007a07dc01d8409093a04a41fe8433062a15ac2cf859d0bfa216c03c8043009206442748495075a0ddc050805a8093001c088403b862e15ac01d40479e5a05fc40e403b807a0c5c39c809700761d940ef81a9066e175459986fd062500ee18b803d03ee103c39c80c101860c542ce8ecf0afe102c2cf80810a72011c1bf8075093604fc08d812b009228642fb85fd060e0dc42e0802f09e6064c01d81e51012013402b81bd032a039c0728151141a30d2026c81b03721c4c02686550cf2013c4e8839112d9013e25f817f029a236407182e108b90136694829b0e2e015c0dc8a450566169c073853502a2283201dc03b03ca01344b9897912de258415880db1992080c46d404d82fe22d40ee89ce809312cc7868436808306ec486403d860a00f420081291eba010418b83ed00922bcc0fc8eac809310047ae83ed0b3a285c0fc85c080830c5c01e8401042e06bc0d681291eba0fd42cc403d86123ae201dcf2d103a05fc0f2403785b603ba01ac3cb185900ce0228397091603ac01c82eb082601f457e840a806305fc77f85df063a19743a3402783ae0002010c5d31a9100561d08d53019611e2007c5c5029e14d2005c80b15a100065488009076600045c5803318fa02e403086250dba0014137400998fa001463d800918ee0d9c54880b9079a0dec79a40099ad62a441df8001171600cc0028c7b18f2107c63e80b9185d001663e8005173631e2002c00518ee2a4479386250dba02e4002835b18ed00160048001171610245a7800518f231f405981410276301c5f28a91077e09ec30e81051782003c05b8c80801300045c58009169e31fc2048c7d18ee2a44793861f0d72010463c85111a1100260048c810002002c5f287670229002e000813b1715002663f800117162a44019803118f900161ee8d08800300540108001178203fc278400198fa2a44000800918f2001463b803d083a28ac6424001800a31dc0108c7f00020f3c548400181da000401081168003001463b80210002009c640816d18fa2a44005803d169e10743268c85049201c439b804e804f009c5f2802118fe005426a846b0f8a191c3768484804f001463b802719022a4463e841b0079009e0b98a1d011631ec24d800518ee005426a8c7d0f5a2a42004c00518ee008463f801509aa0edc22d80d500122f042368dcd0dd235d431e800f0f0e033464082f718f50026002802118ee31fc1db80ff180e2a4401b80b500120182002cc7d000a31e40108c7f077a00d436c8621004e31ec20482cc806b001463c802118fe0ef420c801509aa2a4405c843a804f)) (q (ReplayFast.packedGroup 6 0x1a1433b806700d6019403481b304660ab42f9857b0b621f542548e2108021f02081c73f0d32040c0e8806b00d227f411b857f010e08c4084c4f90acd040e34c86850632284c3b58bd30f11040634c8a130d0a1e245c781b31095021e50987d4810700dc1e5807f808a177a00ec06700d2007403f8a590f6a020c36187f68107020c3b7806900ce01fc52c87b5000a1fa425e85eb006e0074198857b0651020e034806700fe296408a407f836608a40de87ee803b00dc07a80110f1a1fbc27e80091cc21fac3f08483003900de03f810101061e34084876f006e01940348bd30d1219ec25087ef010b153c04e40838dfe00da03fc109020600dc03f86ff0ed101fe084810300fe1de472186551a5200dc5c7819d036629843bd407f8206042401b807f010e020c04280090ef6378c3b48295046206740de853f03ae173427a86890d061c3c33487190d1e2d4437381fd0a6e0b0c2f783bb0c6211cc2014103837209f4088806500d208b433e86591c8604640bd8103175a1e6a08cc67b0d6236aa088c1b9021204440e480370ba601ac03282ed1a9231545a18d0908120e7402c4111974200da081c29500ca01a413e81b90205042e2618ce1088a172c1d0847d10a9042608581090202044441987e91c8619446c78a13062e1f02088c101021600dc03581110fd61f9467086f31a52124437f8bf70f1a06742a787ee822312f4085803700ce01ac0888823088a12a43798d2909221bfc5fb879b033a153c4234111897a019c0358e4302fe194432c8d350d66158c253410b806e046424484eb098204240858317097a1f02085c0370202019c0358a1302221a7c07186f7074e110c25587e90286186c0854119806e0424033806b00ca122418b84eb0982046437c84a70f82284c34f86590255046632d806700ca04aa085cde30f2d042608481010216045618b87b48217045401b810b1c8605fc32a865b0cb234a438386b31d8e0d24071831d146a130421f8ebc822b07bc08483170029042e01b8109062e1bfc3c44109806e0764088403782021fec033803710a2390c3288d350212048c420410982021fec01b88510212390a01bc00910ba00dc43481191c6e1e0c39283170d42045201bc1010216210401b810b024e2102085c06700ca12f408586f90cb604ae695814a821712f4033806b0215048e6d7882e822f32b460c83451939030e03180ab00ce01a42588be901860b2c5294101820211bc08b410b821612a208cce370e4a19fc2bc806500d2281a08bc3190f0604040328069062a1f6c509869d0cf61284004885c822b284c3ed410b888a20ba080c10b02023594420806b022a338441741159aca1be43508a13062a1f6a088c83d1425042e6b28850821319446c78a13000a1f6a080c06700ca04046b283150fb6284c34e869f0cf6196425f814d01c6376c08483190f050426032806909420e5c42e410182020c643bc41018372019c034831514b2005207fc237006503ee1bb82c703ce07a41d187f5101103de01387b081e7077c755842281db143c349404588f600cc0308045090203cc18c80ec81e71b140854045806611ec030831503de011407a831901e61b144d989a71266228c0dc83c681e7018418c803301db00240e440e583162eb2030c011008b1404019c03308f6087a019c04501c600cc1e5853b089a15e423d83690d8a06cc0308320808b0114241847f0d52016a022c03308f60f2c07b8463008a14ec1bf8c1101c900ce7a580f301da03ec25e8033134d03ee07980ed090200cc35e805881e707bc076c4bf08f60f2c07681b70b8e120433280f701c6176c565873f052e1a1400a82b303661b142298317033103b623d83cb1d76390473480e306fe39ac29d82e519be293c07286c5040e06cc2e1877481cb32bc02c40df8896376c20484b881b33c1c60983e3183d03562668f43121d034e2f880ab0c02099c2ce40cf84d2205a066c5d10841032e6cc80148193279409b8d9a804700a40118498818b0c541cb8e0b002103062be8404817b1c343f340bb8b4e02e619885da816f13d40ce81bd0a7e3b2a05ac235174902ce28481bd03923182057c1ef05f102b65b884fa813b2dc432140918d5e355201dc03b1cad023e48381d701b501de2ce8f09067e1432038ce4d1756304a036c3970da608a202fc335150100863f18b811c890056010894100e22f3c00a4021802a00844a2805f00da24fc03b8b4b128101b600a8021128a0cc412c8941036601862e2877480bf0054071848f01ee005600a805f036608a202fc061128a24942a6806d128217142ec873f0d0a005402f8a051e9d017e02f8061128a24942a6806d128217142ec873f0d0a0acc07180150f9211c202fc061128a2494036808f1282220402f827704fa246404787c90305017e2a685c50bb21cfc3428881148a16c42d782b30e7a1b843a287190cd20ad43e381fb03fe075402f89310742354c29984790852058c652408f928201c4030c01517420182036c01500da25145d0806d00c22512036c08f12490056492806d128a0054047c4811261005649f806d128a24942a385df0e7e0054181893e802b249449f806d128a151c07a80e31262171c2ec873d0dc21cfc34280e501ce0ad43e187c7011e0dfc1c089d50b4217ac25e8a73065e0a643068d0f002a2502047c925127e) (ReplayFast.packedGroup 6 0x21e0018632810700242ab407f9966203c65c406b837238e202fc50900c607240de80630026152c03f805f00d617841bb406b80d602ca03fc0130766071203ec5cb018101ae63283c1151501965d8883506c1018e18c85d11bc2018c032858b1c9a05e45ce406580ca004c1d9806b1ad6091c124849119fa0bb43b280fa80e32dac2f082e880d7004c1d981c5092210aa034c17102e628d2032cde100c6029c77d406380c602643338b99048e103a031c32500c6019419285d11a0e0cf406640658a1a031c05540638a1a1ebc2838c131df500ee2a2818e8027004c034806500b21ea44e487a9037a018c4b5803b0baa1b0c49e8d990d0a1ab4038403b835600ea031c7a9037a036c1458237062a22c45d3806280d3004c032805900d214e42aa89cd1392036c2bc800f0e221a34035889104d901ae4e6848f037a366449e8843062e22c409885b70baa116c22e88ff06fe038c14a8b6e80d3004c03283e500b1019e4e18db312d501967a8899109220c9a01dc0db05e2009c47f40138026019418c898d0b8a225401d85390bb61cfc0dc86851b320c54491403b8076149401d898d0b8a06cc03388e3066208dc02140678cbe3cc2032cf5100770164019c38f091e144200fc58b0075004e032801f00b2209401989390aba0a5c0098aca806737840b48cef0a1620941a78067122e2224123803280cf03d419e8de102d233bc285882500ce1e64019cc1314ba00cc203876d01c62012033c0f50baa24bc00a847f0061007e03280671ea2248c14b898d0b8a150c00f80ac80cb0c5c033882500ca01a40de824518ba2cac4574069915a25944e289c7198a17142bd864b02ba368a032c5d70d8606ac07a82f100c9019e7a88009112a254c4c4898d0b8a0e5c340827d0ea1019647d80271389018e5c782088087176c39f86850f020aca01bc1bd13bd00be4e6894f0f9626ea015c4cf09a213b200ec28f0311004e07186a8801f14fc5a84003806e000c39f81028007003c18b801d002606cc0018699006e284c3c485c90bb60fa407a8118803b000c34c80370172171c50987bc8027004c18b800e8027000c01b80130d321a14509801c8027004c05c401d971e1e22009c68519cd003e00186990ca601fc01b806300ce01a40178013069e007427e8043020202e42d285c30b4e003c01582fd0f81010e3298003005e00dc009834f003a08c42e280b90bb614e4062401d81ae0072017c231001200dc03185c50bb614e42a0866f00b1004e00e8e430ef1000e34c867700fe01940348a130006004c3b584a1023213f4088884a8027000c34c807f002606cc0178119072e0232017c003037a004e34c8a13006e1a5c342870b00fe019c03582b3055a2e3c07185af0b62169c3c480ad0662046428a8cf106fe17cc12d84a90f81000e18b800300260e5c0e440138d0a007400181b30566038c15685b1062e19dc03280691bb6003c7158772801f1a5c033806b001d000e03f83170d0a000c1cc808d13aa00bc20086970cee019c035806500d2004a017c6850732275434b867700ce01ac03280690822010c6ed80138026128400787728027019c0358837001f12f4254400380fe000c1ff83890815000e0318685006e020c18b869914261a5c385807f0ab2019c0358065010e16bc2d88295001e084c251802f1e9e004c083837f066203c403e8003055614545a48b29106e15b418784ab169a09845a2407d80c601fc00782130026019c035830908122dec1558be0805f018c041800f00c601fc1098586801f0a542d7807f00c6038404b807d09620344160802f1096003c083409780fe018c033806b00d22fac2bb80d1058101f603f806307f610240468107001e00bc068807d1ada0c4c04b80c2820f042401b40e1852a16bc01b80631e9e038408384090026003c084c0f50f3d041e035806918820aac5c840e180ca01a45a082ab0005003e01b833100fe018c01482a50a0a0b4c0e982310afe003a043c07f00c6021c2dd84a304260f4c03f40878d0a0abc071806301060c5c03f845d08c2021c10981070812038400e806700d62fbc782830f0476045a083c06700ca041c1848b2e820f018c03f82130d0a0abc071845d01060386184810701c1035e7218846810f1a1415780e308c20e3c18b873d010e01fc032806b00d22d741fd8685003a0abc071845d08c2018c0418e3101e212c45ab80d7058200bc09781b102e2059c1328b5916720d145aa40d780d201942588aab164e1d0c5af8b570052049406b810f1671035e03480650d0a0abc071806301ae11d45b086cb09a5035e032806904d62822043c07f006e018c033806b00d210244fd8beb0aee326478284f30582303c11887b901ae171464b8bcb0c262ab4239826a810716fc14982af01c620140cf856e80ff042401b83cb010601fc71b4083810e1cfc04140878d32042401b83cb010e317418b877e80ff1c843a0807e821300dc00e83430022020c39f87490d32074435a823102460c7419b8087021215fc6ab4123824608c4041873f03a200dc00e8343002217541e580091e1215fc022810900622132084c06b00d20422091c23101061cfc0e88699006e00741a1801100d601a442b811909f20cdc2178566803b007401b81038c9608c200ec1030039046650987cc82070c54081411585060152088c76b0d2e)))) (q (q (ReplayFast.packedGroup 6 0x27246f1849701820a544e281d70b9a004c2e886e31db60ecc2a2803b075e22b403780af074233144e38c8b09f214dc38a871b0e6218642334015802a00d402f80db016e23fc02f803510861c74008401f802a00d400880a512d6378c46a800912ca02dc4b340158022029400a801f1bc6125c02180570afa259447d84f102f6025a02bc0150086007c02f88ac80870054042801f806a0044458857d003d005601a801100c6210c00a89c90af227340338dc70fe62eb201ac03501ea004424580be806b00440048011017620e438e4019862e006c27887f30031007e00489c8802b0024008c0150022021400f89bd02fe1bfc47d8295010a025c45689c50b9a075c164831f062e030a00fc05f002100560088085014a017c4b24011814a00544b1896b002200b44b280bb00c21cfc342805713c6245a008c0a5002225a45a383cb00c21cfc38284d90af222244b280a70a4a024c0d98042802b007c4e180990166029400880610e7a1cfc4e08197137a00a401a84f7018e005204cc01f1386065c052806700b200b42c589bd017600a42a380611e12005439f831d0d0a1a6405c40678766004a00fc0c5005a026400f893d112202945a989cd062e22c42bd8066818b02644e4801f127a031418b88b0818b026444880a50afa0314033c27d00cd03160df857d0b56004c156868901b61c3c6544099803e02640628057017601843a486b50e8e1c0c363892e818b00b404cc01f0132031418b803c818b029400880610e7e24ec26c806d10fd0266052801100c21cfc00f805716ee24ec40c893880af0294014401f852e015c0d98d990d161c0c00f889102fe200c343831d063e23fc2ea8b331c9a13044e684e30af215ec23d89c905d622c200fcd990d1a1d2417980a500c2004400f80ba80af015c6cc868d0e92026403080c90175026602b8297112208a40bf880313921a1c2bc831d063e27340628e4c80af026411480568133032405d80990906004a05dc0a5017603d447d40c987d21b145788f4e818f0dfc42440c58baa23fa052cd6500160292061c0851271029618c8315127a030c05289c88187036c1aa88b08183021447d406f810a269a014c0290baa1b0c19b8b33022601bc7848591000a1c742694029817603d400887a111b20c5c1e1887504fa00ac48087930ea1006628280290032082c169831a8057122c24c85050052006441080e5050e069c01580aa81770ad40088f07056a00442eb83c305ca038c2ab8f070a16147c60985bb1c8e1e6205cc0c91dbd016605c806d00b102e601e8058816701cc01e80a7011a37845ea8b33067e1292041c595043101fe2c585990b3a035406980ed09e20364041407380160042016c58b002e083400fc017014e007a015c20f0771002e18c803d0016123c005838f0a21002e00588271db1002e18a802d104e3784015800b0b3d00ae0158de1005a209c03981870b363a4c302407389de00b601580f506d21e4c02c85dd0e7e1a142a6802d01ea0c5476880b8805b0164059882705ca038c147880506ba0d643df89ff047a01fa015c073030600ac05d802d061a08dc14784070e7102ee4fe8073061a13b46f5832a80e701cc015809b0ea501ce41380bb00e61cea05dceef001602ce413859e8057175c05280b31d7600ac09e409f813e180205ccd9914ae233204fc09f0c8102ce05986a5016616dc3e840b3863216b4059857f0c0a17fc04f85b706461e8a059ceef000a03d405281ef023601143c983cb0bb21cfc34c80b30f163cc4172829501c61aa402c80b90af6089417e8948817322f4451803f117502ce1e580450f26176439f81d10d3204b422582a90966180c39a87ed07de0a7465f855e815b029c74881e106320bc400083190022036c0eb8f5103d9023605386fb0a4216d400485bb17aa167c1468247011a134477d408d97aa3a9c04640a784521474369409d89a22cca047c0db011e075c0bf88de81331754198803080bb1964381814880b70264346874900ba26c402d882b038612b476a847b013a14e42ef849101b5027602e809d1361026602d805d136202b40718d9b014d017602e809901b6018439f868500b6278c053c3171269026637f805d814e02644b089ad11e60a5402d817f062e24d418f805c814f016c0f780f5064a036a02dc0a7136202cc415805b0172378c24b88f3199226dc27885d11db603b460940b98132258445280a71362016c15e86ad04fa078c4d6405b8166029c4d885390a963d4c02d40b3814e26c4452834f01b5029e04888a48133359404c89b1014b0c6401e409981b603d4030873f0d0a06f46cc83151269025e5e98e771b55024610e803c811b2f5405585f10b36099c300403d807a005c1cb840b022a0c6a01ec397007a3aec734844b1bb60c5422a8283102608a408681a50826193404f85f9003900f600b803d0b2238ec68e403d8b3a00f41a88604807b005c01e840a802f002427e82c5002e0c541cb85231b723a5465180a4802f0e5c16284fd0a4636e4651808d0422005c1488c12811b00241628e95014a0c6a030c0610662177c04b823700890186030833101fe177a030c3310bbe02e42e283210172170c19885df00c2393418e86df0aba024c60981bd011a024204bc5d51db611ec030858b17da39342ce850f09e10236694874101760ab2001c00314f5) (q (ReplayFast.packedGroup 6 0x8401385e304a235240e28059010a008c7c48007001a0c6c07d802100160a142cb8288804f124400540219aca002a00ec027004202a400585d107ee02146f080290b3a164c37181c90066014c04a801d0a0e01e403281330bfa07d425a401d8052167400585d11bc200cc02980950b3e2ec42f080850152104c22c803503ea12d42fe801c806b025433987de8067009c18d40299bc2002c2e883f7019e00a42cb809f051100a600585d1004e17941ac831a804f002c5e7800b063217442c2802101520fdc0428de1004e164c014825f0156081403d840f0826092c7ae881f034a19b2014cde100b2174437883f701da14342cb824700d2178c2f2810d0975009e0058e4f0b3a0a1414440218152002c2e8844b0435005e0df8d990d121a0c3918d8f052e0082005c76500160c64178800100ae00cc0eb804e8017015c00580170b16072402a80270b6a15c40198d09026a155c6308c3b0a62319a013cbed0b161a9472681791826099c7448083013d002e02b800f09f200cc01e8135000601540228ecb0015006601680ad00ae0bc40dc80270031002e6648d99005100260f780090916002a004c58b001200cc2cc81f917da00d476d807e8037072402a82f10ebd002e27583570035000e005800280bf002c047405d801603da020c00b0081015e00580da80ab002c2b0404f801607b2025c00b0c2d01260058970808b002c399403f8016224201dc00b106100e600587fc806f002c47b4031801622e2017c00b0f0900ae00589068053002c468401f80161f7200cc00b10f5004e00588a8801f002c00f800b006e000c009897d003200a44a78d990d121c3c00780da8053002c009831512f9006600583190e65004e005801313b205fc00c80db062e230c01e83a90005004e00c831700160064009833701b6002400185d51a0e3c242bf89bb10d6230c03e82d900b1004e0058913003200a44ec863f062e002c461803d00160a540018733002606fc5c985a916a61a24345844b0e1e1964381851706fe376c73480e30eb900a60058019001200a418b87328053002c4898009000607bc00884bd16a617d4346819c8033002c00c801f812201b446140198016253c14b85a30686000c00c88c3037e007c31f8012803f002c4a78d990d0634d40f78011024200bc02582d10e55006600580190162276200cc00b13760064005834302fe253c48980f90ee20d2408d81210d66004401987030b5a0164260847d1d790066005817f129e21ac00c831d0456046c0908011069616b42fe80768033002c2ea89bb1666180406d84c10afe006423e801e8033002c4dd85cb097e000c271870100661c5c02c804f06bd002e00585d7005a00e2005c0b300e6175400580290032152476d81ef1bc23bec18d807b01a50066059802b0032175c4e889ab0066016401f89ce803302cc00c804500e6018439f869700160f2c01585d7067a00a401887f11236257c0cd801100660d2c01d8043893e027405540318baa00c201fc5570f4a00fa01dc28d123d006601e800b003100ae01d8317005500ee01d80f500c2192439f403b81ea018439f803b01c60c0a01dc1bd01ea0cc4030873f00760114342870b15b2283c3eb837f08c216dc38e800b019600c448e403b8066142441440398b1600cc6e3402b80160c6c2848028803300a418d4003807207bc008885f136a11140158019129607bc008812113be12f401d89770e4e22fc0a2817b0c36233c115890d00060c7416f8b32803300e40f7848b10be126401d8018807300ec4e980390e9e183c0198059008611f44da4043889600ec4bb800501520c6c4a5812d0086000c31a87bb06e60b4448640439b3601743454039808600444da801500b217ac01d89d312ee130c23e80390c29010e008803b13a6252c3a7803300b226d423e83a5033500ee01d8237121a0c6445f8487039226d414a8a450d061a3c2c585cf01b606ac0eb8d3d05ce27b461e831d1c9a16d42b88b9b186611cc2968bb480770c644ef8733136a0c544a5844901b6172c27c8297117e2164522822f009201ac344868304f209fc2c0811d02421c8c42780870aca111c30340038be6217c071800313a6122c77289b500220c5c4a5812109d613047ad86f90d4211dc38e890c8007039c071821d0be621640bf803b0d061a2c3428d350cb21c0c3568349069a094c0218011136a130c6708daf00aa139420b811f0005015623e80bc808717cc42c8e4108f6123c4da84e309ce016426084c7098a10e40da403b807600140718e4108f605fc2f9894b052e36640d980430e0e138c26085ad02361dc411583951219010e4a5844b0d6a196c3508349069a0c7418f8277121a1754021824b04023ab478482fd05460ec2021c5f300ea1f6406f403b82fe004418b894b024236640d989b50336130c22286f90dde1ad43508075069a18b4725403993a617cc18a80330e9e01644da84c3088a11f427187010dca354c06d4035892e00ec79d8d5100b22fdc4168597006a00e407d403b97ee155420a80391aa200d469c80590dc613c470b80fa806b00d45fb808106da37f45ce403597ee15540e280348073105404281c8806b10ac1f38058803f00cc02c4015891e00e400a838f091e116c2dd86a901d603a47aa858b05a5005602a8cee802715f465540118022002400f8035002a) (ReplayFast.packedGroup 5 0x2402b8017000e0cec010800b00061544416802700ba016400080d300be10340b2400b801e002401f8509003e007429c800a8023003c004803f003e007429c803d0051003600f801d0a7200240068ded146a0092006c00d004e008400f801d001200442aa81c5196e17840b581c900b200c41bb40118042005c178400d801a004400b8007003e0024017802d0b1639340d5804d1a7216dc2da821300ae15c40e783ef085a134c0bb8013002a0162009c00309ea004c139802b021600da012c03d004900c6796881d02fe01c2017c01f007a3ca400f801d0a720024012c00f007e00a2009c003008206fc14a80310c6e004a006c025001a05cc0458aab004200246898492804b00242c58e4d0b6a028a006c02702e600342fb8024804f008400b808505e1009600b80211a720bc2010c017062a001a00bc01f003a00f400b802f0b2e008419685571762019408280248043007400b801f007a0c6c2ab8b3d053e0cdc00e80170042007c01e833d0baa009c2f0836501122864077402f803e3c244fe83370635005e010801f007a007429c80090aaa015c007800300aa005c78489fd16560c7402580b50091005e00e801f007a155402a80030042003c2ea85390afe1c24100801706360cdc59e8c37022600140064017804200742aa801f007a165c2ea8315002e060a014c00b0005009e2ea8d4f0aad009619e801d0bc2057a010c01f0d8608dc18d401f803e008401286a517da162c6098077047210b4703401f803e00962ea8020803f007c010c317000d007e00f86ff004a0fdc00e80a70006378400e8539004201dc03d857f0826182c207402580121bfc00f803f0022007405380030a72009a00fc6ff001d00762cf8f07004a004400e800704ee00a4042803d011a0c645ea8057001e0a3459984f9063a127c01c801f00760d1c22285cb109e1aaa014cf07003a001c2ea8009004a2e7c00880570006003c01f853f004f15e42f582b8804b007400385d507ee3aec01080950b3e13b4146831a804317541fb833d0085005e0078003005e005c00f401d862e1e4401e8bd5075e088c002801d0ba200241bf8057007a000c02c853d1e0e003c2f48045007e009200ecf071a0e167c18a8db517aa001477d400d825e33b406e8d2c8017015459540078042007400585d10012001c3c7816b0f660812003c00b1e52002c248800b0ba20074004800d196e05d404d8a351a2634e46a481c50042178c1288597000e00a422d400780b22f0c011800708ae117c07d400d8016174401385e3004209441a0800d089e3e240148457000d00a6754846308260c6c24c805104823c32006c00b0ba2))) (q (q (ReplayFast.packedGroup 3 0x155400f80850392005c371875f0bc20ddc02c4001802e001c00683390042007c00e80030bfa002c000802d022a15440138a5101e6003c02c8019187e35a46fa81c0800300340048017000e0ce4010801f04e2015417881c90002017c5408bff1a66310a005c00d000617f402b8021002e007c00e800b00220f7c138801a80230034001801d0bfa155c005c0570042005c00e8551004e14741388d6b00321d7a001c01f007a002c1bf8009007e007429c800300223044007401180ae008400b801f0b16004a005c0570042005c00f800b007a0044009c1ab1afa2e6c00d400b802e001c2c581290b16007400685f90b22) (ReplayFast.packedGroup 2 0xe00e80010aaa17443bb80010922000c0008017000e00342fe858b025200742c8855500b2007c04281c906720cec010800906ee011c0388507081d000e000801d0aaa0164042801f004200240018047038a01c400085d1002e00842ff8007001a0cec00485b309a5000e00085d1003a15543bb8001003a)) (q (ReplayFast.packedGroup 1 0x424880010ba2005c001801d0aaa007c04281c90dc6001c006833b0eee016c00480a1004603f2004c01d000217440068021003e00242cb87cf1d0d) (ReplayFast.packedGroup 0 0xb8007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24877 : (runProg 6 (evenMask 217) (s24877,get4 s24877 0) p24877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h106 h107 h115 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u106 (R u102 Z2391 102) 106) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u94 := (R (R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s24877 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4480 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z6714 u68 68),Z1023,Z1023⟩,⟨(R u102 Z1905 102),Z7404,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z305 7),Z5228,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1199 20),(R (R Z6796 u28 28) u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2250,(R Z7594 u28 28),Z2250,Z2250⟩,Z3550⟩,⟨⟨(R u76 Z576 76),Z5488,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u94 Z1475 94),(R Z6881 u68 68),(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨(R Z783 u12 12),(R Z5674 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1715,(R Z7072 u28 28),Z1715,Z1715⟩,Z2837,Z4246⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4594 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R Z6732 u68 68),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z7461,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353⟩,⟨⟨(R u71 Z328 71),(R Z5278 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z6816 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z7696 u28 28),Z2313,Z2313⟩,Z3596⟩,⟨⟨(R u14 Z609 14),(R Z5523 u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1559,Z6899,Z1559,Z1559⟩,(R (R Z2608 u118 118) u122 122),Z3805⟩,⟨⟨(R u65 Z843 65),(R Z5700 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z7153 u104 104),Z1773,Z1773⟩,(R u57 Z2938 57),Z4348⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4643,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1110 94),(R Z6753 u68 68),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2055 u56 56),Z7506,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3425⟩,⟨⟨(R u71 Z362 71),(R Z5305 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z6839 u28 28) u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R (R Z7762 u28 28) u104 104),Z2401,Z2401⟩,Z3645⟩,⟨⟨(R u14 Z663 14),(R Z5567 u115 115),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1600,Z6947,Z1600,Z1600⟩,Z2674,Z3860⟩,⟨⟨(R u26 Z884 26),Z5819,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1825,(R Z7217 u28 28),Z1825,Z1825⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4391⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4695 u115 115),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1149 7),(R Z6776 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7550,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3472⟩,⟨⟨Z436,(R Z5445 u107 107),Z436,Z436⟩,⟨Z1389,(R Z6860 u68 68),Z1389,Z1389⟩,(R Z2475 u64 64),Z3716⟩,⟨⟨(R u7 Z722 7),(R (R Z5620 u107 107) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u128 128),Z6979,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2741,(R Z3939 u107 107)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5864 u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1852,Z7314,Z1852,Z1852⟩,Z3117,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4484,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R Z6719 u68 68),Z1049,Z1049⟩,⟨(R u102 Z1957 102),Z7416,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3319⟩,⟨⟨(R u7 Z312 7),Z5239,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1222,(R Z6802 u68 68),Z1222,Z1222⟩,⟨(R u106 Z2280 106),(R Z7613 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3568⟩,⟨⟨(R u76 Z584 76),(R Z5494 u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u94 Z1481 94),Z6887,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2560,Z3775⟩,⟨⟨(R u76 Z801 76),Z5680,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z7090 u104 104),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R Z2851 u63 63),Z4315⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4603 u107 107) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R (R Z6738 u28 28) u68 68),Z1089,Z1089⟩,⟨(R u7 Z1997 7),Z7471,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373⟩,⟨⟨(R u71 Z332 71),(R Z5283 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R Z6821 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2320,(R Z7723 u104 104),Z2320,Z2320⟩,Z3613⟩,⟨⟨Z641,(R Z5527 u115 115),Z641,Z641⟩,⟨(R u127 Z1583 127),Z6918,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2620,Z3824⟩,⟨⟨(R u65 Z851 65),(R (R Z5791 u107 107) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z7157,Z1790,Z1790⟩,(R u57 Z2942 57),Z4354⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4654 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1119 94),(R (R Z6759 u68 68) u104 104),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2105 u42 42),(R Z7517 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3443⟩,⟨⟨Z387,Z5423,Z387,Z387⟩,⟨Z1370,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1370,Z1370⟩,⟨(R u127 Z2430 127),Z7799,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3656⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5573,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6953,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u20 Z2681 20),Z3864⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5826,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1829,Z7225,Z1829,Z1829⟩,(R u57 Z3022 57),Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6782 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z7568 u28 28),Z2194,Z2194⟩,Z3512⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5449 u115 115),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1393,(R Z6865 u68 68),Z1393,Z1393⟩,Z2487,Z3725⟩,⟨⟨(R u71 Z736 71),Z5628,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),(R Z7011 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2757,Z4195⟩,⟨⟨(R u20 Z973 20),Z6183,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7333 u28 28),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u62 (R u57 Z3129 57) 62),Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4492,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1064,(R Z6723 u68 68),Z1064,Z1064⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7437,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3326⟩,⟨⟨(R u71 Z318 71),Z5245,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R Z6808 u28 28) u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z7623 u104 104),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3574⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5501 u115 115),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1490,(R Z6891 u28 28),Z1490,Z1490⟩,(R Z2581 u58 58),Z3783⟩,⟨⟨(R Z808 u78 78),Z5685,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u102 Z1750 102),Z7112,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u127 (R u120 Z2859 120) 127),Z4324⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4616 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u30 30),(R (R Z6743 u68 68) u104 104),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),(R Z7491 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382⟩,⟨⟨(R u7 Z337 7),Z5290,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6825 u68 68),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2336,(R (R Z7743 u28 28) u104 104),Z2336,Z2336⟩,Z3617⟩,⟨⟨(R Z649 u78 78),(R Z5552 u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u127 Z1589 127),Z6923,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2632,Z3835⟩,⟨⟨Z859,(R (R Z5802 u107 107) u115 115),Z859,Z859⟩,⟨(R (R Z1817 u107 107) u115 115),Z7189,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u57 Z2947 57),Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4667,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z6766 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z7523 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451⟩,⟨⟨(R u65 Z418 65),Z5429,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z6847 u28 28) u68 68),Z1375,Z1375⟩,⟨(R u127 Z2443 127),(R Z7810 u104 104),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3665⟩,⟨⟨Z705,(R Z5589 u107 107),Z705,Z705⟩,⟨(R u94 Z1634 94),Z6964,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u120 Z2704 120),Z3874⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5839,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1834,Z7274,Z1834,Z1834⟩,(R u127 (R u121 Z3045 121) 127),(R Z4403 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5213 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z6786 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,Z7584,Z2202,Z2202⟩,Z3524⟩,⟨⟨(R Z514 u12 12),(R Z5475 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6869 u68 68) u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3735⟩,⟨⟨(R u71 Z745 71),Z5636,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z7046,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2766 u118 118) u125 125),Z4206⟩,⟨⟨(R u20 Z980 20),Z6415,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1893 u38 38),(R Z7361 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u62 Z3182 62),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,(R Z6728 u68 68),Z1073,Z1073⟩,⟨(R u7 Z1984 7),(R Z7447 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339⟩,⟨⟨(R u71 Z322 71),Z5252,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z6812 u68 68),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u76 Z2288 76),(R Z7673 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3591⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5514,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6895,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R Z2586 u58 58),Z3789⟩,⟨⟨(R u1 Z823 1),Z5691,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z7132 u28 28) u104 104),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z4342⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4628,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1104 94),(R Z6748 u68 68),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2048,Z7497,Z2048,Z2048⟩,Z3388⟩,⟨⟨(R u7 Z341 7),Z5296,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R Z6833 u68 68),Z1355,Z1355⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7752 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3633⟩,⟨⟨(R u14 Z654 14),Z5560,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u127 Z1594 127),Z6934,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2666,Z3841⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5809 u107 107) u115 115),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1821,Z7204,Z1821,Z1821⟩,(R u121 Z2957 121),Z4376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4685,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6771 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2177 106),(R Z7529 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3456⟩,⟨⟨(R u65 Z427 65),Z5437,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z6854 u68 68),Z1384,Z1384⟩,⟨Z2461,Z7828,Z2461,Z2461⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R Z5593 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1643 94),Z6973,(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2719,Z3878⟩,⟨⟨Z932,Z5848,Z932,Z932⟩,⟨Z1838,(R Z7297 u28 28),Z1838,Z1838⟩,(R (R Z3092 u58 58) u64 64),Z4414⟩⟩,⟨⟨⟨(R u102 Z286 102),Z5218,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u20 Z1183 20),(R Z6790 u68 68),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2213,(R Z7590 u28 28),Z2213,Z2213⟩,Z3530⟩,⟨⟨(R u76 Z522 76),Z5481,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1470 u30 30),(R (R Z6876 u68 68) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2518 57),Z3741⟩,⟨⟨(R u71 Z751 71),(R Z5643 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z7061,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2777 62),Z4227⟩,⟨⟨(R u20 Z989 20),Z6447,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z1899 102),(R Z7388 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3255 127),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4481,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z6715 u68 68),Z1032,Z1032⟩,⟨Z1911,(R Z7406 u104 104),Z1911,Z1911⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z308 7),Z5229,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1206 u56 56),(R Z6799 u68 68),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,(R Z7595 u28 28),Z2259,Z2259⟩,Z3563⟩,⟨⟨(R u76 Z578 76),(R Z5489 u115 115),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u94 Z1476 94),Z6884,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2550 121),Z3762⟩,⟨⟨(R u76 Z790 76),(R (R Z5675 u107 107) u115 115),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7075,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z2848 u56 56),Z4247⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4595 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z6733 u68 68),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z7463 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355⟩,⟨⟨(R u71 Z329 71),(R Z5279 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z6817 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,(R Z7707 u104 104),Z2316,Z2316⟩,Z3610⟩,⟨⟨Z625,Z5524,Z625,Z625⟩,⟨Z1574,Z6900,Z1574,Z1574⟩,(R (R Z2611 u118 118) u122 122),Z3806⟩,⟨⟨(R u65 Z845 65),Z5703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z7154,Z1782,Z1782⟩,(R u57 Z2939 57),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1113 94),(R (R Z6754 u28 28) u68 68),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2083,(R Z7512 u28 28),Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u71 Z363 71),Z5308,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R Z6840 u28 28) u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R Z7768 u28 28),Z2402,Z2402⟩,Z3647⟩,⟨⟨(R u14 Z665 14),Z5568,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1606,(R Z6949 u28 28),Z1606,Z1606⟩,(R u20 Z2675 20),Z3861⟩,⟨⟨Z897,Z5821,Z897,Z897⟩,⟨Z1826,Z7220,Z1826,Z1826⟩,Z3018,Z4393⟩⟩,⟨⟨⟨Z194,(R Z4702 u115 115),Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z6779 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7557 u104 104),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3473⟩,⟨⟨Z440,Z5446,Z440,Z440⟩,⟨Z1390,(R Z6861 u68 68),Z1390,Z1390⟩,(R Z2477 u64 64),Z3718⟩,⟨⟨(R u7 Z723 7),Z5625,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6985,Z1659,Z1659⟩,Z2743,Z3947⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5959 u68 68),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1858,Z7320,Z1858,Z1858⟩,(R (R Z3118 u122 122) u128 128),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4486,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1056,(R Z6720 u68 68),Z1056,Z1056⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z7418 u104 104),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,Z3321⟩,⟨⟨(R u7 Z315 7),Z5241,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),(R Z6804 u68 68),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z7614,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3569⟩,⟨⟨(R u76 Z585 76),Z5495,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1484,Z6888,Z1484,Z1484⟩,Z2567,Z3776⟩,⟨⟨(R u76 Z802 76),Z5681,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1744 102),(R Z7097 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u127 (R u120 Z2853 120) 127),Z4318⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4604 u107 107) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z6740 u68 68),Z1095,Z1095⟩,⟨(R u71 Z2016 71),(R Z7479 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375⟩,⟨⟨(R u71 Z333 71),Z5285,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u26 Z1296 26),(R Z6822 u68 68),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2321,(R Z7725 u104 104),Z2321,Z2321⟩,Z3614⟩,⟨⟨Z644,Z5528,Z644,Z644⟩,⟨Z1585,Z6919,Z1585,Z1585⟩,Z2623,Z3825⟩,⟨⟨(R u65 Z853 65),(R Z5796 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u107 107),(R Z7163 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2944 57),Z4355⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4655 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1125 u118 118),(R Z6760 u68 68),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7518,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),Z5424,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z6844 u28 28) u68 68),Z1372,Z1372⟩,⟨(R u127 Z2435 127),Z7800,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3658⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5575,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6954 u104 104),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u20 Z2682 20),Z3866⟩,⟨⟨(R Z913 u84 84),(R Z5830 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,Z7232,Z1830,Z1830⟩,(R u57 Z3032 57),Z4398⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4716,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z6783 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z7578 u28 28),Z2196,Z2196⟩,Z3519⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z5450,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u76 Z1426 76),(R Z6866 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3729⟩,⟨⟨(R u71 Z739 71),Z5630,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z7019,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2758,Z4199⟩,⟨⟨(R u20 Z974 20),Z6299,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1869 u68 68) u104 104),Z7337,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R u62 (R u57 Z3130 57) 62),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4494 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,(R Z6724 u68 68),Z1067,Z1067⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z7444 u28 28),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,Z3327⟩,⟨⟨(R u71 Z319 71),(R Z5249 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z6809 u68 68),Z1235,Z1235⟩,⟨Z2285,(R Z7625 u104 104),Z2285,Z2285⟩,Z3575⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5504,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1499 u125 125),Z6892,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2582 u58 58),Z3784⟩,⟨⟨Z811,Z5687,Z811,Z811⟩,⟨(R u102 Z1751 102),Z7121,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4623,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1101 u30 30),(R Z6744 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z7494,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3384⟩,⟨⟨(R u7 Z338 7),Z5292,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z6829 u28 28) u68 68),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7746 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3618⟩,⟨⟨(R Z650 u78 78),(R Z5553 u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1590,Z6925,Z1590,Z1590⟩,Z2634,Z3837⟩,⟨⟨Z864,(R Z5803 u107 107),Z864,Z864⟩,⟨Z1818,(R Z7192 u28 28),Z1818,Z1818⟩,(R (R u57 Z2948 57) u58 58),Z4370⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4674 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6767 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z7524 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452⟩,⟨⟨(R u65 Z421 65),(R Z5434 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z6848 u68 68),Z1376,Z1376⟩,⟨(R Z2449 u107 107),(R Z7823 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),Z5590,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z6966 u104 104),Z1637,Z1637⟩,Z2706,Z3875⟩,⟨⟨Z917,Z5841,Z917,Z917⟩,⟨Z1835,(R Z7283 u104 104),Z1835,Z1835⟩,(R u121 Z3048 121),Z4406⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5215,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6787 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z7586,Z2204,Z2204⟩,Z3525⟩,⟨⟨(R Z515 u12 12),(R (R Z5476 u107 107) u115 115),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,(R Z6870 u68 68),Z1447,Z1447⟩,Z2507,Z3737⟩,⟨⟨(R u71 Z746 71),(R Z5638 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z7048 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2767 u118 118) u125 125),Z4223⟩,⟨⟨(R u20 Z982 20),Z6423,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1894 u38 38),Z7363,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u62 Z3191 62),(R Z4450 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,(R Z6729 u68 68),Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R (R Z7448 u28 28) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3341⟩,⟨⟨(R u71 Z324 71),(R Z5253 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z6813 u68 68) u104 104),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2295,(R Z7690 u28 28),Z2295,Z2295⟩,Z3593⟩,⟨⟨Z599,Z5515,Z599,Z599⟩,⟨(R u94 (R (R Z1547 u78 78) u90 90) 94),(R Z6896 u104 104),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u94 (R (R Z1547 u78 78) u90 90) 94)⟩,Z2590,Z3792⟩,⟨⟨(R u1 Z825 1),(R Z5693 u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1757 102),Z7145,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z4343⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4630 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z6749 u68 68),Z1105,Z1105⟩,⟨(R Z2052 u38 38),Z7499,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3390⟩,⟨⟨(R u7 Z342 7),(R Z5298 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z6834 u68 68) u104 104),Z1358,Z1358⟩,⟨(R u62 Z2351 62),(R Z7753 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3635⟩,⟨⟨(R u14 Z657 14),Z5562,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u127 Z1595 127),(R Z6936 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2668,Z3854⟩,⟨⟨(R u20 Z877 20),(R Z5812 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1822,(R Z7205 u28 28),Z1822,Z1822⟩,(R u121 Z2961 121),(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4686,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6772 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7530 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3458⟩,⟨⟨(R u65 Z428 65),(R Z5438 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R Z6856 u68 68),Z1385,Z1385⟩,⟨Z2463,Z7830,Z2463,Z2463⟩,Z3694⟩,⟨⟨(R u7 Z716 7),Z5594,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1644 94),Z6975,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2725,Z3879⟩,⟨⟨Z943,(R Z5853 u115 115),Z943,Z943⟩,⟨Z1842,Z7300,Z1842,Z1842⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4415⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5220,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u20 Z1187 20),(R Z6791 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2242,(R Z7591 u28 28),Z2242,Z2242⟩,Z3531⟩,⟨⟨(R u76 Z525 76),Z5482,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1471 u30 30),(R Z6878 u68 68),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u57 Z2524 57),Z3756⟩,⟨⟨Z758,(R Z5645 u115 115),Z758,Z758⟩,⟨(R u65 Z1703 65),Z7062,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2781 62),Z4231⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6471,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z1900 102),Z7398,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3256 127),Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4482,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z6716 u68 68),Z1044,Z1044⟩,⟨Z1914,Z7412,Z1914,Z1914⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z309 7),Z5231,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R Z6800 u68 68),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z7596 u28 28),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3564⟩,⟨⟨(R u76 Z579 76),Z5490,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u94 Z1478 94),Z6885,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u121 Z2551 121),Z3763⟩,⟨⟨(R u76 Z791 76),(R Z5676 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1735 u38 38),(R Z7077 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2849 u56 56) u63 63),Z4248⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4598 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R Z6735 u68 68),Z1083,Z1083⟩,⟨(R u7 Z1995 7),(R Z7469 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3359⟩,⟨⟨(R u71 Z330 71),(R (R Z5280 u107 107) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z6818 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,(R Z7713 u104 104),Z2318,Z2318⟩,Z3611⟩,⟨⟨Z637,Z5525,Z637,Z637⟩,⟨(R Z1577 u63 63),Z6901,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2612 u118 118) u122 122),Z3809⟩,⟨⟨(R u65 Z847 65),(R Z5789 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z7155,Z1787,Z1787⟩,(R u57 Z2940 57),(R Z4351 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4650,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z6756 u68 68),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z7515,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3428⟩,⟨⟨(R u71 Z368 71),Z5418,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1368,(R (R Z6841 u28 28) u68 68),Z1368,Z1368⟩,⟨Z2406,Z7778,Z2406,Z2406⟩,Z3649⟩,⟨⟨(R u14 Z667 14),Z5570,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1614,Z6950,Z1614,Z1614⟩,(R u20 Z2676 20),Z3862⟩,⟨⟨Z909,(R Z5823 u115 115),Z909,Z909⟩,⟨Z1827,(R Z7222 u104 104),Z1827,Z1827⟩,(R u57 Z3020 57),Z4394⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4703 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6780 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2191,(R Z7559 u104 104),Z2191,Z2191⟩,Z3501⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z5447,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1391,(R Z6863 u68 68),Z1391,Z1391⟩,(R Z2478 u64 64),Z3719⟩,⟨⟨(R u7 Z725 7),Z5626,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z6992 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2744,(R Z3955 u115 115)⟩,⟨⟨(R Z969 u115 115),(R Z5963 u68 68),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1865 u104 104),(R Z7322 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z3119 u122 122) u128 128),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1058,(R (R Z6721 u28 28) u68 68),Z1058,Z1058⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7427,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z3323⟩,⟨⟨(R u7 Z316 7),(R Z5242 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R Z6806 u68 68),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2282 106),Z7615,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3570⟩,⟨⟨(R u76 Z588 76),Z5497,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1485,Z6889,Z1485,Z1485⟩,Z2572,Z3778⟩,⟨⟨(R u76 Z803 76),(R Z5682 u115 115),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1746 106),Z7100,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u120 Z2854 120),Z4319⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4614 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R Z6741 u68 68),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),(R Z7481 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378⟩,⟨⟨Z334,Z5286,Z334,Z334⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6823 u68 68),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z7735 u28 28),Z2332,Z2332⟩,Z3615⟩,⟨⟨(R Z646 u78 78),Z5530,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u127 Z1586 127),Z6920,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2625,Z3830⟩,⟨⟨(R u65 Z854 65),(R (R Z5797 u107 107) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7165 u104 104),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u57 Z2945 57),Z4356⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4659,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z6762 u68 68),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7520,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3446⟩,⟨⟨(R u1 Z398 1),Z5425,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z6845 u28 28) u68 68),Z1373,Z1373⟩,⟨(R u127 Z2437 127),Z7801,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3661⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5579 u115 115),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6958,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u20 Z2686 20),Z3868⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5833,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z7256 u28 28),Z1831,Z1831⟩,(R u57 Z3033 57),Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5209,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6784 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z7581,Z2198,Z2198⟩,Z3521⟩,⟨⟨Z493,Z5452,Z493,Z493⟩,⟨(R u76 Z1430 76),(R Z6867 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2503 u110 110) u128 128),Z3732⟩,⟨⟨(R u71 Z740 71),Z5632,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z7027 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2761,Z4202⟩,⟨⟨(R u20 Z976 20),Z6351,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z7353 u28 28),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u62 (R u57 Z3131 57) 62),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4496 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R (R Z6726 u68 68) u104 104),Z1070,Z1070⟩,⟨Z1977,(R Z7445 u28 28),Z1977,Z1977⟩,Z3328⟩,⟨⟨(R u71 Z320 71),Z5250,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6810 u68 68),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u76 Z2286 76),(R Z7633 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3579⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5509,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6893,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R Z2584 u58 58),Z3786⟩,⟨⟨(R u1 Z814 1),(R Z5688 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),(R Z7123 u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u127 Z2865 127),Z4338⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4626,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1102 u30 30),(R Z6746 u68 68),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),Z7495,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3385⟩,⟨⟨(R u7 Z339 7),(R Z5293 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z6831 u68 68),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7749 u28 28) u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z651,(R (R Z5554 u107 107) u115 115),Z651,Z651⟩,⟨Z1591,(R Z6927 u104 104),Z1591,Z1591⟩,Z2635,Z3839⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5805 u107 107),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1819,Z7195,Z1819,Z1819⟩,(R u121 Z2955 121),Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4675 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6768 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2164 106),(R Z7525 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3454⟩,⟨⟨(R u65 Z422 65),Z5435,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z6849 u68 68),Z1377,Z1377⟩,⟨Z2454,(R Z7825 u104 104),Z2454,Z2454⟩,Z3689⟩,⟨⟨(R u7 Z710 7),Z5591,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z6971,Z1638,Z1638⟩,(R u120 Z2709 120),Z3876⟩,⟨⟨(R u20 Z924 20),(R Z5843 u115 115),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1836,(R Z7285 u104 104),Z1836,Z1836⟩,(R u127 (R u121 Z3057 121) 127),Z4407⟩⟩,⟨⟨⟨Z247,Z5216,Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z6788 u68 68) u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z7588 u28 28),Z2207,Z2207⟩,Z3527⟩,⟨⟨(R Z518 u12 12),(R Z5477 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,(R (R Z6874 u68 68) u104 104),Z1461,Z1461⟩,(R u57 Z2509 57),Z3738⟩,⟨⟨(R u71 Z748 71),Z5639,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z7054,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2769 u118 118) u125 125),Z4225⟩,⟨⟨(R u20 Z983 20),(R Z6431 u104 104),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1895 u38 38),Z7366,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4451 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z6730 u68 68),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z7451 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351⟩,⟨⟨(R u71 Z325 71),Z5254,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z6814 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2304,(R Z7691 u28 28),Z2304,Z2304⟩,Z3594⟩,⟨⟨(R u14 Z602 14),Z5517,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,Z6897,Z1553,Z1553⟩,Z2602,Z3801⟩,⟨⟨(R u1 Z827 1),Z5694,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1758 106),(R Z7147 u104 104),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z4346⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4631 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1107 94),(R Z6750 u68 68),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7500,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3422⟩,⟨⟨(R u7 Z343 7),Z5299,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1359,(R Z6835 u68 68),Z1359,Z1359⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z7759 u28 28) u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3641⟩,⟨⟨(R u14 Z659 14),Z5564,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u127 Z1597 127),Z6939,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2669,Z3858⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5817,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1823,(R Z7210 u104 104),Z1823,Z1823⟩,(R u121 Z2962 121),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4687,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z6774 u68 68) u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7547 u104 104),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3469⟩,⟨⟨(R u65 Z430 65),Z5439,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R (R Z6858 u68 68) u104 104),Z1386,Z1386⟩,⟨Z2469,(R Z7844 u104 104),Z2469,Z2469⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R Z5618 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1646 94),Z6976,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2735,Z3881⟩,⟨⟨(R Z964 u84 84),(R Z5855 u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,(R Z7302 u104 104),Z1846,Z1846⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4416⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5223,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u20 Z1193 20),(R Z6793 u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2247,(R (R Z7592 u28 28) u104 104),Z2247,Z2247⟩,Z3533⟩,⟨⟨(R Z545 u107 107),Z5484,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1472 u30 30),(R Z6879 u68 68),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2538 121),Z3758⟩,⟨⟨(R u14 Z761 14),Z5648,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1704 65),(R Z7063 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2790 62),(R Z4235 u115 115)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6639,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u102 Z1902 102),Z7400,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u127 Z3257 127),Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4483,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R Z6718 u68 68),Z1046,Z1046⟩,⟨Z1923,(R Z7413 u28 28),Z1923,Z1923⟩,Z3318⟩,⟨⟨(R u7 Z310 7),(R Z5238 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1217 120),(R (R Z6801 u68 68) u104 104),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u106 Z2279 106),(R Z7607 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3566⟩,⟨⟨(R u76 Z582 76),Z5492,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u94 Z1479 94),Z6886,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R Z2556 u115 115),Z3764⟩,⟨⟨Z794,(R Z5678 u107 107),Z794,Z794⟩,⟨(R u106 Z1740 106),(R Z7085 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R Z2850 u56 56) u63 63),Z4314⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4602 u107 107) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z6737 u68 68),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z7470,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372⟩,⟨⟨(R u71 Z331 71),(R Z5281 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R (R Z6819 u28 28) u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,Z7714,Z2319,Z2319⟩,Z3612⟩,⟨⟨Z638,Z5526,Z638,Z638⟩,⟨(R Z1579 u63 63),Z6905,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2616,Z3823⟩,⟨⟨(R u65 Z849 65),(R Z5790 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z7156,Z1788,Z1788⟩,(R u57 Z2941 57),Z4353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1116 94),(R Z6757 u68 68),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2097 57),Z7516,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3430⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z5419,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1369,(R (R Z6842 u28 28) u68 68),Z1369,Z1369⟩,⟨Z2408,(R Z7798 u104 104),Z2408,Z2408⟩,Z3651⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z5572 u115 115),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6952,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2680,Z3863⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5824,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z7224,Z1828,Z1828⟩,(R u57 Z3021 57),Z4395⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4704 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6781 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2193,Z7566,Z2193,Z2193⟩,Z3503⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z5448,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1392,(R (R Z6864 u68 68) u104 104),Z1392,Z1392⟩,(R Z2480 u64 64),Z3722⟩,⟨⟨(R u71 Z733 71),(R Z5627 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z6999 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2745,Z4194⟩,⟨⟨(R u20 Z971 20),(R Z6003 u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1866 u68 68) u104 104),Z7332,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R (R Z3120 u122 122) u128 128),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4490,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1062,(R Z6722 u68 68),Z1062,Z1062⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z7428,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,Z3324⟩,⟨⟨(R u7 Z317 7),Z5243,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),(R Z6807 u68 68),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7616,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3572⟩,⟨⟨(R u76 Z591 76),(R Z5499 u115 115),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1487,Z6890,Z1487,Z1487⟩,Z2579,Z3780⟩,⟨⟨Z804,Z5683,Z804,Z804⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z7102 u104 104),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u120 Z2855 120),Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4615 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R Z6742 u68 68),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z7490,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3380⟩,⟨⟨(R u7 Z335 7),Z5288,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z6824 u68 68) u104 104),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,(R Z7741 u28 28),Z2334,Z2334⟩,Z3616⟩,⟨⟨(R Z647 u78 78),(R Z5551 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u127 Z1588 127),(R Z6922 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2629,Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5798 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z7166 u104 104),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u57 Z2946 57),Z4362⟩⟩,⟨⟨⟨Z88,Z4666,Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z6764 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7522 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3449⟩,⟨⟨(R u65 Z415 65),Z5427,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z6846 u28 28) u68 68),Z1374,Z1374⟩,⟨(R u127 Z2441 127),(R Z7808 u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3663⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5582,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u94 Z1633 94),(R Z6961 u28 28),(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u120 Z2703 120),Z3873⟩,⟨⟨(R Z915 u90 90),(R Z5838 u115 115),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R Z7267 u104 104),Z1833,Z1833⟩,(R u57 Z3034 57),(R Z4402 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5210,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6785 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R Z7583 u104 104),Z2200,Z2200⟩,Z3522⟩,⟨⟨Z512,(R Z5474 u107 107),Z512,Z512⟩,⟨(R u76 Z1439 76),(R Z6868 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3733⟩,⟨⟨(R u71 Z742 71),(R Z5633 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z7029 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2764,Z4203⟩,⟨⟨(R u20 Z977 20),(R Z6411 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,(R Z7356 u28 28),Z1871,Z1871⟩,(R u62 Z3181 62),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z6727 u68 68),Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R Z7446 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333⟩,⟨⟨(R u71 Z321 71),Z5251,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6811 u68 68),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u76 Z2287 76),Z7667,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3589⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5513,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6894,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R Z2585 u58 58),Z3787⟩,⟨⟨(R u1 Z817 1),Z5689,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z7130 u28 28),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u120 Z2911 120),Z4339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4627,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z6747 u68 68),Z1103,Z1103⟩,⟨Z2035,(R Z7496 u104 104),Z2035,Z2035⟩,Z3386⟩,⟨⟨(R u7 Z340 7),Z5294,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R Z6832 u68 68),Z1352,Z1352⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7750 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u14 Z653 14),Z5559,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u127 Z1592 127),Z6932,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2637,Z3840⟩,⟨⟨(R u26 Z873 26),(R (R Z5807 u107 107) u115 115),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1820,Z7202,Z1820,Z1820⟩,(R u121 Z2956 121),Z4374⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4679,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z6769 u28 28) u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2171 106),(R (R Z7526 u28 28) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3455⟩,⟨⟨(R u65 Z424 65),Z5436,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z6852 u68 68),Z1379,Z1379⟩,⟨Z2459,Z7827,Z2459,Z2459⟩,Z3690⟩,⟨⟨(R u7 Z713 7),Z5592,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z6972 u28 28),Z1640,Z1640⟩,(R (R Z2716 u84 84) u115 115),Z3877⟩,⟨⟨(R u20 Z926 20),(R Z5845 u115 115),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1837,Z7293,Z1837,Z1837⟩,Z3071,Z4408⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5217 u115 115),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1182,(R Z6789 u68 68),Z1182,Z1182⟩,⟨Z2210,(R Z7589 u28 28),Z2210,Z2210⟩,Z3528⟩,⟨⟨Z519,(R Z5479 u107 107),Z519,Z519⟩,⟨(R Z1469 u30 30),(R (R Z6875 u68 68) u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2512 57),Z3739⟩,⟨⟨(R u71 Z749 71),Z5641,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z7058 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2770 u118 118) u125 125),Z4226⟩,⟨⟨(R u20 Z986 20),Z6435,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,Z7380,Z1897,Z1897⟩,(R u127 Z3254 127),Z4455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4590 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R Z6731 u68 68),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z7454,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352⟩,⟨⟨(R u71 Z327 71),Z5256,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z6815 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,(R Z7695 u28 28),Z2310,Z2310⟩,Z3595⟩,⟨⟨(R u14 Z603 14),Z5519,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1554,Z6898,Z1554,Z1554⟩,(R (R Z2607 u118 118) u122 122),Z3803⟩,⟨⟨(R u65 Z840 65),Z5696,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z7152,Z1770,Z1770⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z4347⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z6751 u68 68),Z1108,Z1108⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7502 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3424⟩,⟨⟨(R u7 Z344 7),Z5301,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z6837 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z7761 u28 28) u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3642⟩,⟨⟨(R u14 Z661 14),Z5566,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u127 Z1598 127),(R Z6941 u104 104),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u20 Z2670 20),Z3859⟩,⟨⟨(R u26 Z882 26),(R Z5818 u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1824,Z7216,Z1824,Z1824⟩,(R u121 Z2963 121),Z4390⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4688,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1148 7),(R Z6775 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7548,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3471⟩,⟨⟨(R u65 Z431 65),Z5441,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z6859 u68 68),Z1388,Z1388⟩,Z2472,Z3703⟩,⟨⟨(R u7 Z720 7),(R Z5619 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z6977 u104 104),Z1649,Z1649⟩,Z2740,Z3915⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z5858,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1847,(R Z7310 u28 28),Z1847,Z1847⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4422⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5227,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z1194 20),(R Z6795 u68 68),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2248,(R Z7593 u28 28),Z2248,Z2248⟩,Z3534⟩,⟨⟨(R u76 Z573 76),Z5486,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u94 Z1474 94),(R Z6880 u68 68),(R u94 Z1474 94),(R u94 Z1474 94)⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨(R u14 Z774 14),(R Z5673 u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1712,Z7068,Z1712,Z1712⟩,Z2825,Z4239⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z6713 u68 68),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z1903 102),(R Z7401 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4478 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24877 ok24877)
