import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s12563 : Store4 := (node (node (node (node (node (lf 155653) (lf 35738356244535) (lf 3293449) (lf 9150539925943575281722)) (node (lf 81605370723245044590002182) (lf 13490512069) (lf 1138788) (lf 855785093397463048)) (node (lf 1269787) (lf 531472590289027094) (lf 9150404801462079504412) (lf 122055857864726)) (node (lf 32438613270563) (lf 135255434215590) (lf 15033172054) (lf 999917877820325958))) (node (node (lf 1597587) (lf 4362469408) (lf 3195163) (lf 1116998268758032448)) (node (lf 3288473609) (lf 606276) (lf 981884783653765174) (lf 828744804203675660)) (node (lf 15944663597068) (lf 14564368585) (lf 1116978477548732444) (lf 7305793446681575456800)) (node (lf 4228259887) (lf 974947) (lf 1008906378532012076) (lf 4228259887))) (node (node (lf 7231862348606289805445) (lf 1613893) (lf 3293511) (lf 1117009263874310228)) (node (lf 14161207443) (lf 1646737) (lf 116557561380948) (lf 7010528436916257636364)) (node (lf 35736342732817) (lf 122060489179290) (lf 116560447045686) (lf 882806693175001126)) (node (lf 417811) (lf 8121147479) (lf 1117009263874179116) (lf 417811))) (node (node (lf 221195) (lf 927851487757353094) (lf 85771235803164) (lf 1117019159478976612)) (node (lf 12416376981) (lf 48384216547348) (lf 100066027552796) (lf 999907978860085268)) (node (lf 15235080355) (lf 6913040483) (lf 123158187999296) (lf 122058542874686)) (node (lf 12953526455) (lf 16712122552) (lf 8043735279319965663286) (lf 12953526455)))) (node (node (node (lf 1106053) (lf 4362592287) (lf 3162383) (lf 9150485886046581620800)) (node (lf 1695889) (lf 13490495625) (lf 100064886702124) (lf 999906878543134728)) (node (lf 120409073885339) (lf 66526426882133) (lf 8486457122796149047324) (lf 7010483408616565243930)) (node (lf 837765199679471754) (lf 66527500755045) (lf 16643981398) (lf 122060287049816))) (node (node (lf 1409359877) (lf 12953518240) (lf 3244321) (lf 1008916274136924232)) (node (lf 1187981) (lf 5302214727) (lf 1116992772206690358) (lf 7010456379322219577356)) (node (lf 87971467575444) (lf 1117015867454554312) (lf 12885426220) (lf 828755800930730020)) (node (lf 7449600047) (lf 811059) (lf 1116994970222805036) (lf 7449600047))) (node (node (lf 581639) (lf 6778691653) (lf 3285391) (lf 119853479051350)) (node (lf 46731190509587) (lf 5839167571) (lf 116557293060180) (lf 891789699013197836)) (node (lf 12953329821) (lf 15034212570) (lf 12214632502) (lf 122058140074022)) (node (lf 12550824083) (lf 974903) (lf 136347495612460) (lf 12550824083))) (node (node (lf 1269899) (lf 1035941177349128326) (lf 360459) (lf 5534689829625983565832)) (node (lf 14564139159) (lf 117112149942421) (lf 119857237147676) (lf 5903651740395191353366)) (node (lf 6778363941) (lf 15504007331) (lf 116561655005256) (lf 108864000032838)) (node (lf 1531963) (lf 7919747134) (lf 981884780365398070) (lf 1531963)))) (node (node (node (lf 1597573) (lf 105015911309487) (lf 3178773) (lf 105560230510656)) (node (lf 1695879) (lf 7181393995) (lf 123154631229484) (lf 891787499989942280)) (node (lf 981886983751221386) (lf 53332287332425) (lf 85769021210652) (lf 7453250302382673575962)) (node (lf 26941055131685) (lf 61030076801099) (lf 126458870415456) (lf 26941055131685))) (node (node (lf 4630683653) (lf 13356277955) (lf 3260715) (lf 1008922871206690900)) (node (lf 1812111379) (lf 1695943) (lf 1035930178205564986) (lf 7305631306099873546252)) (node (lf 2214846491) (lf 6107578394) (lf 14630469676) (lf 7969876235535350530084)) (node (lf 104465350082726) (lf 2023635) (lf 105559827677228) (lf 104465350082726))) (node (node (lf 1630343) (lf 109964384813188) (lf 3219847) (lf 123152416637014)) (node (lf 14295474325) (lf 6107619411) (lf 123154631229526) (lf 828747003763834900)) (node (lf 15101075617) (lf 1843297) (lf 105565599039546) (lf 999917875672842278)) (node (lf 294932) (lf 16712130791) (lf 123152416636972) (lf 294932))) (node (node (lf 1946263557) (lf 40136939708425) (lf 12483387450) (lf 7969660047360073564168)) (node (lf 14563844233) (lf 972894631594852500) (lf 954848888547016732) (lf 828753600967917590)) (node (lf 11074289796) (lf 55531914428452) (lf 126457259802696) (lf 12348932200)) (node (lf 32438948806682) (lf 3260675) (lf 1116992771199778870) (lf 32438948806682)))) (node (node (node (lf 1204363) (lf 105565935550638) (lf 3227927) (lf 981890278997311552)) (node (lf 1140957193) (lf 119860593516682) (lf 837769595577647158) (lf 828743704692031500)) (node (lf 15944730714125) (lf 12691792317210438565960) (lf 1008892085149630492) (lf 7305658338692754096160)) (node (lf 24741830492172) (lf 58830449360938) (lf 136354877866086) (lf 24741830492172))) (node (node (lf 13221601413) (lf 13624729795) (lf 3309873) (lf 981901273710936148)) (node (lf 12013707411) (lf 14966972615) (lf 1116998269764829248) (lf 999889286625263628)) (node (lf 4228112411) (lf 122610245001371) (lf 16643981356) (lf 972867686445547556)) (node (lf 1466419) (lf 1728691) (lf 109957874253868) (lf 1466419))) (node (node (lf 1188989884648439812) (lf 98530627489893313900199942) (lf 819740903416971292) (lf 1008926170010091610)) (node (lf 12282159251) (lf 981901281160872082) (lf 1008926172627337306) (lf 7010483405318030360596)) (node (lf 12013838499) (lf 15101321433) (lf 109964048269376) (lf 855785095679164458)) (node (lf 135802505322647) (lf 66528373178456) (lf 136347495727148) (lf 135802505322647))) (node (node (lf 79174300680324) (lf 57730333745221) (lf 1106006) (lf 675614717875765256)) (node (lf 14564139145) (lf 48934106587159) (lf 85769020866588) (lf 999907978994302998)) (node (lf 819750800901554310) (lf 57731273252903) (lf 123159530176596) (lf 891820485338775620)) (node (lf 104466155389082) (lf 3178761) (lf 1008906379203444790) (lf 104466155389082))))) (node (node (node (node (lf 286725) (lf 4362592315) (lf 3326217) (lf 1116994970223034426)) (node (lf 1187979) (lf 14564270279) (lf 15436144742) (lf 122058139828232)) (node (lf 50031738724379) (lf 1777753) (lf 9150422815860589019164) (lf 6125039693076896153626)) (node (lf 58827831877675) (lf 127008761233574) (lf 819286) (lf 972886378143219782))) (node (node (lf 1597603) (lf 106115691389089) (lf 3244315) (lf 954873079279550536)) (node (lf 3288604689) (lf 606220) (lf 1008906381418037302) (lf 6125012663782550487052)) (node (lf 17594132365324) (lf 16711885013) (lf 1035913683316555804) (lf 999907979665391648)) (node (lf 7449485359) (lf 974931) (lf 1035927976698888236) (lf 7449485359))) (node (node (lf 73735) (lf 5704851525) (lf 3342663) (lf 9150621005030519259220)) (node (lf 14161240211) (lf 1843345) (lf 981901276328181844) (lf 101164465389580)) (node (lf 53330676293661) (lf 120410617757850) (lf 12214517814) (lf 891813892429758502)) (node (lf 3959873587) (lf 8121147447) (lf 119852807929900) (lf 3959873587))) (node (node (lf 352267) (lf 8486430125394151096454) (lf 981870490002604060) (lf 136347495776356)) (node (lf 14563860629) (lf 46734747664404) (lf 105563585773596) (lf 891794097059708948)) (node (lf 12013887651) (lf 7181475939) (lf 12885721152) (lf 104465953570878)) (node (lf 136902151184567) (lf 136905708208312) (lf 8265096208204882935862) (lf 136902151184567)))) (node (node (node (lf 1138821) (lf 4228341815) (lf 3211535) (lf 8043735284817523802176)) (node (lf 1433739) (lf 14564270217) (lf 102263909990444) (lf 882780300735184904)) (node (lf 120409073868947) (lf 53332287348809) (lf 954848890023739420) (lf 7305631313796454940698)) (node (lf 95668988559498) (lf 57731273498697) (lf 123159932829786) (lf 14899069032))) (node (node (lf 4630585349) (lf 4765294659) (lf 3277089) (lf 9150593976835685220424)) (node (lf 1187977) (lf 7449731147) (lf 1116992772475125814) (lf 7305604284502109274124)) (node (lf 87971467575436) (lf 1794139) (lf 13422362668) (lf 7453250307880231714852)) (node (lf 11745452199) (lf 679987) (lf 900825483422728236) (lf 11745452199))) (node (node (lf 1122439) (lf 117111478853827) (lf 3309935) (lf 119853881704534)) (node (lf 46731190509573) (lf 6107603027) (lf 1117009264881107028) (lf 5682272796012252938260)) (node (lf 15100813469) (lf 123160269373646) (lf 126456051843126) (lf 101166210678822)) (node (lf 409636) (lf 7986798679) (lf 1008926169741606956) (lf 409636))) (node (node (lf 1400971) (lf 1646665) (lf 1138732) (lf 5903624711100845686792)) (node (lf 10805747849) (lf 119311307415701) (lf 123155772080156) (lf 828747003898052630)) (node (lf 6778298373) (lf 57731139018789) (lf 13422477384) (lf 108864000081990)) (node (lf 34638576050203) (lf 966718) (lf 1008906378532274230) (lf 34638576050203)))) (node (node (node (lf 1138823) (lf 864796144299327662) (lf 3195157) (lf 8265123235300205346880)) (node (lf 1695919) (lf 120410416439491) (lf 126450682658823) (lf 7969903241739952013320)) (node (lf 1286173) (lf 66526963769429) (lf 1116978477548617756) (lf 855785094605422618)) (node (lf 26941055131661) (lf 61030076604459) (lf 136354475212896) (lf 26941055131661))) (node (node (lf 9463472261) (lf 13624713411) (lf 3309867) (lf 116554944135252)) (node (lf 1812127763) (lf 1827023) (lf 102263910383674) (lf 828752500785184780)) (node (lf 2214846487) (lf 6107512858) (lf 15033172012) (lf 882795693897973796)) (node (lf 35737416605713) (lf 2023603) (lf 105560230330412) (lf 35737416605713))) (node (node (lf 1188959098322862084) (lf 116561655931012) (lf 100064886702087) (lf 1117015860944044118)) (node (lf 954848892909928580) (lf 14698586323) (lf 9328951382) (lf 7010456383720266088468)) (node (lf 2885984291) (lf 794712) (lf 12482953274) (lf 122056931606566)) (node (lf 34638307581975) (lf 16712130743) (lf 1117015860944044076) (lf 34638307581975))) (node (node (lf 3020136461) (lf 57730333745223) (lf 12886040640) (lf 999880490263674888)) (node (lf 14564139157) (lf 117112082825364) (lf 85767678689308) (lf 999890386807996438)) (node (lf 1351812) (lf 1892455) (lf 136352864600136) (lf 999907981678657598)) (node (lf 105015911211163) (lf 3293443) (lf 8265123229802647207990) (lf 105015911211163)))) (node (node (node (lf 1335435) (lf 105015844192430) (lf 3277079) (lf 8486511185782886891584)) (node (lf 2214731789) (lf 119860392116362) (lf 954863185889493046) (lf 7010429357724455305228)) (node (lf 18143888187405) (lf 136904298930389) (lf 9150593952646429409308) (lf 7305676353091263610912)) (node (lf 1433647) (lf 7449960551) (lf 16643981418) (lf 1433647))) (node (node (lf 11074183301) (lf 14161600707) (lf 3350935) (lf 9150566961834990714964)) (node (lf 14161191059) (lf 1695945) (lf 981894679258415176) (lf 6272640659568023879692)) (node (lf 4228112407) (lf 120410684874907) (lf 102266795671606) (lf 828755801064947750)) (node (lf 450611) (lf 135255098540210) (lf 116554004594732) (lf 450611))) (node (node (lf 900799099506311300) (lf 98531217785703672605851654) (lf 837755301926486044) (lf 1008926170412744794)) (node (lf 100065692762246) (lf 1744981) (lf 119856096428122) (lf 7231862348601457147924)) (node (lf 15235063971) (lf 15101321377) (lf 116561118134336) (lf 122060286918704)) (node (lf 9076653869361651925158) (lf 8121139304) (lf 136347495776300) (lf 9076653869361651925158))) (node (node (lf 85771571798154) (lf 48933166948361) (lf 14630871130) (lf 7231862342004387381256)) (node (lf 972865490509791368) (lf 48934106488855) (lf 1116978477548273692) (lf 891795196571336726)) (node (lf 1035927981061849222) (lf 61029808136231) (lf 14227898452) (lf 999917877686108228)) (node (lf 102816283967642) (lf 3211529) (lf 100062672486454) (lf 102816283967642))))) (node (node (node (node (lf 286739) (lf 4362592311) (lf 3195149) (lf 7822320312737077985344)) (node (lf 1187975) (lf 13490512009) (lf 1138794) (lf 7305793433487435923464)) (node (lf 85231410240267290920763402) (lf 53332287348821) (lf 9150485866255372320796) (lf 6272613645666841002010)) (node (lf 90067113590792198824411146) (lf 135255433986214) (lf 15435874390) (lf 122059079090246))) (node (node (lf 7158066364012550996100) (lf 106115624272032) (lf 3277083) (lf 9150539933640156676168)) (node (lf 9731940489) (lf 4966613004) (lf 1035927979182309430) (lf 6272586616372495335436)) (node (lf 88521223397525) (lf 16711950553) (lf 1116978477548781596) (lf 999917875270189088)) (node (lf 4228243499) (lf 974899) (lf 100062672109612) (lf 4228243499))) (node (node (lf 188423) (lf 6778593349) (lf 3277145) (lf 1117009263874359380)) (node (lf 1220629) (lf 123159128375440) (lf 1008922873824018516) (lf 855785093665898508)) (node (lf 10625756950164884652048) (lf 999919527894007962) (lf 119858981978166) (lf 909828290939273254)) (node (lf 12550856883) (lf 974951) (lf 123151745466412) (lf 12550856883))) (node (node (lf 614411) (lf 1035937878814244998) (lf 85771235967004) (lf 7305541231908302716936)) (node (lf 10805764233) (lf 48384216432660) (lf 109961632350236) (lf 972858890352525332)) (node (lf 15235113123) (lf 7181492323) (lf 126456722931776) (lf 122058945527876)) (node (lf 16711622839) (lf 16711876792) (lf 954863183674900534) (lf 16711622839)))) (node (node (node (lf 1204357) (lf 106115691405495) (lf 3244303) (lf 981890277923536960)) (node (lf 1695883) (lf 1663051) (lf 116557561364524) (lf 7453376393276635529224)) (node (lf 837755303000948874) (lf 66526963769431) (lf 981870486714236956) (lf 828753601236353050)) (node (lf 102266259726474) (lf 66527500755017) (lf 136354072559706) (lf 102266259726474))) (node (node (lf 1409392645) (lf 5033730115) (lf 3309863) (lf 1117002666804543560)) (node (lf 1319057) (lf 7449731143) (lf 102263910219834) (lf 6272613637970259607564)) (node (lf 86321998758028) (lf 50033349713947) (lf 14227767340) (lf 101166076002340)) (node (lf 12819226795) (lf 64877763379250) (lf 954868679756480556) (lf 12819226795))) (node (node (lf 1237127) (lf 116561655931074) (lf 3252619) (lf 1117012562409111638)) (node (lf 5704491029) (lf 5704933443) (lf 119856096297046) (lf 6125012668180596998164)) (node (lf 106113677893777) (lf 15034212558) (lf 12214681654) (lf 101166210727974)) (node (lf 409620) (lf 7986798647) (lf 1117012562409111596) (lf 409620))) (node (node (lf 1663115) (lf 48933166964805) (lf 12214919222) (lf 828743704423596040)) (node (lf 12416458901) (lf 118761551708356) (lf 10469802012) (lf 7305631311597431685142)) (node (lf 11074289796) (lf 57181383442500) (lf 123158724870216) (lf 122060287705176)) (node (lf 34088820293674) (lf 901182) (lf 100062269718582) (lf 34088820293674)))) (node (node (node (lf 1204359) (lf 105565935583414) (lf 3227925) (lf 981890278594658368)) (node (lf 927837190414745734) (lf 981897982089117834) (lf 126453166161964) (lf 999917873659576328)) (node (lf 18143888236565) (lf 66526426865737) (lf 8265123215508996046876) (lf 122058139975706)) (node (lf 24741897609229) (lf 60480320979018) (lf 15435874404) (lf 24741897609229))) (node (node (lf 13221568645) (lf 14161584323) (lf 3178801) (lf 1117009263874195540)) (node (lf 10134659219) (lf 13893198023) (lf 1116994971498381370) (lf 7231862344203410636812)) (node (lf 4228128799) (lf 50033282596890) (lf 819244) (lf 891802893152731172)) (node (lf 11215908654132681342992) (lf 1859795) (lf 1116998268757737516) (lf 11215908654132681342992))) (node (node (lf 9740205138888510980100) (lf 1630279) (lf 10470121500) (lf 7114358870)) (node (lf 10256632915856606773254) (lf 14295916739) (lf 9329000534) (lf 6272613642368306118676)) (node (lf 2886000675) (lf 6510280736) (lf 123157785346106) (lf 122056931655718)) (node (lf 531458844581576742) (lf 16577781943) (lf 126450683117612) (lf 531458844581576742))) (node (node (lf 80999653353768227677749252) (lf 48933166964745) (lf 13422878792) (lf 7969669054559328321544)) (node (lf 14563942537) (lf 118761551593620) (lf 85768618213404) (lf 122058139942934)) (node (lf 10846928735012479320070) (lf 61029942616135) (lf 14227783764) (lf 999917877283455038)) (node (lf 104466155454634) (lf 3318163) (lf 981884781036519478) (lf 104466155454634)))) (node (node (node (lf 1597579) (lf 4362584112) (lf 3293463) (lf 9150593972437638709312)) (node (lf 3288473613) (lf 981897982089117834) (lf 100064618528822) (lf 5682272791614206427148)) (node (lf 17594132414484) (lf 15101272277) (lf 1035913683048103964) (lf 891800691847594016)) (node (lf 3288719403) (lf 7449960495) (lf 100061329932332) (lf 3288719403))) (node (node (lf 13221666949) (lf 14161633475) (lf 3162439) (lf 1008922871475208276)) (node (lf 10403111059) (lf 1843407) (lf 109960223293512) (lf 828753600296828940)) (node (lf 1318945) (lf 122060489244874) (lf 105565330604086) (lf 101166210220070)) (node (lf 483379) (lf 2023543) (lf 1008922871206674476) (lf 483379))) (node (node (lf 1138699) (lf 98531217821732469624815622) (lf 954848892238331932) (lf 1117012562409193562)) (node (lf 10805764245) (lf 48933972254741) (lf 1117015861950873696) (lf 828753600833699860)) (node (lf 11476983971) (lf 15101272225) (lf 12885606464) (lf 882809992917844030)) (node (lf 9076626847213796245654) (lf 8121139288) (lf 7379562420672666271798) (lf 9076626847213796245654))) (node (node (lf 85771370446980) (lf 57729259970569) (lf 15033491552) (lf 738665112659066888)) (node (lf 972878685320429704) (lf 47834326425623) (lf 7822239228152575868956) (lf 999917874599100438)) (node (lf 1035927981531652230) (lf 4353900032388126785574) (lf 126458065109076) (lf 972885278631592004)) (node (lf 855786745484361882) (lf 3227913) (lf 1116992771199893558) (lf 855786745484361882))))) (node (node (node (node (lf 77978150488493595035746308) (lf 4362592303) (lf 3244301) (lf 8043681241621995257920)) (node (lf 1433745) (lf 14564270277) (lf 16644137080) (lf 7969876220142187741192)) (node (lf 85232590831888008332066826) (lf 48934106603593) (lf 954848889621086236) (lf 828750302701420570)) (node (lf 90068884532267569981440010) (lf 1108012517094375590) (lf 868438) (lf 122059079139398))) (node (node (lf 872488965) (lf 12953567392) (lf 3211553) (lf 981894675970048072)) (node (lf 10805715085) (lf 557068) (lf 100064887128118) (lf 828747003226963980)) (node (lf 720662262378037388) (lf 16711885001) (lf 12214255660) (lf 828753601907441700)) (node (lf 7449468971) (lf 811091) (lf 1116992771199516716) (lf 7449468971))) (node (node (lf 319495) (lf 55531042054213) (lf 3318163) (lf 1008926169741606998)) (node (lf 1946329107) (lf 1728595) (lf 1008922874092453972) (lf 7305793435686459179020)) (node (lf 10805813393) (lf 123160269373646) (lf 123157516910646) (lf 972878685722574886)) (node (lf 12550824099) (lf 974935) (lf 7114244140) (lf 12550824099))) (node (node (lf 1155211) (lf 1035941177416278150) (lf 1116978478555529244) (lf 7969624018563054534664)) (node (lf 12416376969) (lf 119311307530437) (lf 10469687324) (lf 122055723646996)) (node (lf 6778298403) (lf 15504007363) (lf 136352327729216) (lf 122059079745606)) (node (lf 16711688377) (lf 966766) (lf 9150539923744552026166) (lf 16711688377)))) (node (node (node (lf 1335429) (lf 106115691405487) (lf 3326223) (lf 1008911876090413120)) (node (lf 1433735) (lf 6107521091) (lf 119856096297004) (lf 999907978054778888)) (node (lf 981870491076804746) (lf 66526426882121) (lf 85768618557468) (lf 828755800259641370)) (node (lf 102266058326154) (lf 66527500738633) (lf 15033204832) (lf 102266058326154))) (node (node (lf 2483134469) (lf 5033746499) (lf 3162411) (lf 981901273039814740)) (node (lf 1543675923) (lf 1695947) (lf 1008908580441292858) (lf 7010483400919983849484)) (node (lf 87971467526284) (lf 6107578442) (lf 704556) (lf 909817289648767012)) (node (lf 12819226791) (lf 2023651) (lf 981890277923356716) (lf 12819226791))) (node (node (lf 1368199) (lf 954873085387358340) (lf 3187075) (lf 123152013983830)) (node (lf 10182981046450943836164) (lf 5704933395) (lf 123154362794070) (lf 6272586620770541846548)) (node (lf 123708011454621) (lf 14967062734) (lf 136351656640566) (lf 999907980068044838)) (node (lf 3355738132) (lf 7986667575) (lf 123152013983788) (lf 3355738132))) (node (node (lf 1155085) (lf 57729259987013) (lf 12214951990) (lf 7305577260705321746440)) (node (lf 12416360585) (lf 118761551708308) (lf 136349911810076) (lf 999887088273063958)) (node (lf 1351842) (lf 57181383442468) (lf 13422592072) (lf 14899675246)) (node (lf 34088820293658) (lf 3195139) (lf 100062672371766) (lf 34088820293658)))) (node (node (node (lf 1597575) (lf 105565935583406) (lf 3162391) (lf 8486484164185122619456)) (node (lf 1187857) (lf 113263322349706) (lf 9329000492) (lf 6272559594774731063308)) (node (lf 18143888236557) (lf 66526963769417) (lf 981870487385358364) (lf 828753601639006240)) (node (lf 26941055082509) (lf 60480320978986) (lf 16643981412) (lf 26941055082509))) (node (node (lf 10000375941) (lf 15235326147) (lf 3260721) (lf 8265123246295321624660)) (node (lf 10403094675) (lf 14966972619) (lf 105562176667712) (lf 7453223273088327909388)) (node (lf 2080595991) (lf 122610245066907) (lf 868396) (lf 999910178957115428)) (node (lf 1369121227842879504) (lf 1859763) (lf 109956934729772) (lf 1369121227842879504))) (node (node (lf 9740205138888510980100) (lf 56630687899719) (lf 85771235459100) (lf 136347495727190)) (node (lf 10256777031044682629126) (lf 14698569875) (lf 136348502523990) (lf 828750302298767380)) (node (lf 11476967587) (lf 794656) (lf 136351925076026) (lf 101166478655530)) (node (lf 105015642841239) (lf 2039929) (lf 7114358828) (lf 105015642841239))) (node (node (lf 702640716170477700) (lf 57729259986953) (lf 14228217940) (lf 999881589775319048)) (node (lf 14564139169) (lf 48934106587207) (lf 1035913683047645212) (lf 999903580947726358)) (node (lf 127005875364007) (lf 61029942616103) (lf 119860995244116) (lf 7969885260326791331908)) (node (lf 104466155454618) (lf 3350935) (lf 981884781439172662) (lf 104466155454618)))) (node (node (node (lf 1335443) (lf 4362584096) (lf 3162395) (lf 105560230625344)) (node (lf 2214731785) (lf 5033730061) (lf 100064886964278) (lf 6272568601973985820684)) (node (lf 17594132414476) (lf 136903762026697) (lf 85769021325340) (lf 7305766425083811184672)) (node (lf 3288719399) (lf 13503516619794991923246) (lf 981884780365135916) (lf 3288719399))) (node (node (lf 13221798021) (lf 15235375299) (lf 3260743) (lf 116555346903124)) (node (lf 12013723795) (lf 1843401) (lf 116557292945492) (lf 828755799320117260)) (node (lf 35736342749213) (lf 122060489244826) (lf 109963377180726) (lf 855785095410728998)) (node (lf 417827) (lf 991351) (lf 116555346772012) (lf 417827))) (node (node (lf 106507) (lf 127007486189767) (lf 85770967367708) (lf 1117015860944076896)) (node (lf 10134659209) (lf 48384216547396) (lf 10469343260) (lf 7969885233938512265236)) (node (lf 12013854883) (lf 1859683) (lf 119859653066816) (lf 891817192172601406)) (node (lf 9076653868811560468630) (lf 16712122584) (lf 8265006136212335362102) (lf 9076653868811560468630))) (node (node (lf 253969) (lf 57730333745161) (lf 819211) (lf 828753600028393480)) (node (lf 972878685320413320) (lf 531473140380483654) (lf 819740900799725596) (lf 972859989864153110)) (node (lf 1400875) (lf 135255434215622) (lf 136353669906516) (lf 122058944872516)) (node (lf 1564735) (lf 3260681) (lf 1035927976967716918) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p12563 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1236246849109361c0c2508699820610cc24f44d5861a1332248c43508ae0f0c033806b00d20f7418684d503061c3c35f811706ad123618980cd05c20e8c1ee4457886a122434f848d0d46115c1e180670032002c03486970922034c06681510dae1b4408b86988d470f0c356869709211a7e21a808b00ce006c0348703091e05e434f84890d9a022c03481030dd61c340e9821b0e251a7e35d8456886b079c243869f0daa1224351845703861b042468703091e040c21a46c188ae1aa606681cc8d4712241e186ad0d821244246869786260f720f5c6970d5207ac35146d58d3e122a367c1bb03991a7e34f84708d83019c03486bb81a204b2356c06700d21c22257c0c5025912b6257878f061a12b2351c06700d21a8c354469f8d9a1ab438282230116006c0bc845508de1c44033806b00e61aec34f81d30d811b2e381847a8d5b079c24387050d961ab440084588d5b1a5c0c1808b0436129c354469780d61b3c34b811702321b5234bc6cf00ce01ac34b81150d591b2e401870300da01ac034845508f6121408186ca8e23060c2424709829e04aa382c06700d2052409380c50f951c0e03680690dd30b4c1a146d9829204aa365c18305221c42351c6a303a61b2c374811b0d391b3600c80da8d47019c03487030d9a046c35146cf80ce01ac03486a50e0a046c36744a78416129a357c20b09411aa603380690d371aa434d86d902321aba354c6a90e111c1e03380690e0e1a9c08d86d09007006400580d29003082c3db44c389860c4c26c422582920892369c14b02551aa6369811b0d511a6e08a81170d351ffe2bd82450ad11ff60c181ec8ff7058c0b283ba8ff307cc08643e9878a0fa23fbc36306e11fd6209809500d207ea25ec249048612f23f9c35b058911260188448882701ac0d68094830b09ec16e80550826033a0aac19302aa06123f8c03f0049054e0a9819503091fbe1b383d50775096e156837504b51fb61cb81ff02fe07d21d0c3a107cd1fae10681c503e91fa619283e48fab07fc3ea47e785920c1417047e5816e04323f1c1ad0431094e16982ec849b093400882528fc306ec0e547df85a60bba3eec109067d1f6e1df83dc8fb30c0c06882ee83e306f40f8415782ae062a3ebc143023d1f5609e8224866b0b2c19a47d3807201da205c02b04e2096c2058054827704ec0e980d48fa300e403c47a585660d3201bc03700f1085e10b87a504311f3e00480768f8b00dc03b47a5838a07ea3cdc0b501b51e4e15c8266889f08c415c879e889b0ac43cf444b8836001a224c2dd019d029e053807880a70ff40294237806e01f211ac237046a0eea0d2c0ad058904160d28104880f017c203444782661e4a000c1330001014e021805280b3010c02c405580860152083c061020d0976024825c84b7012412d407580be01d212cc04904b1035e02280d681ab011406a4415889a105202bc44f00ad1116223844a8857112422243f1889210aa003c3f1000d1e561e887b8886301ac3d2442580a21e5203ec06700f905e60278178852f01b414b429b80da0a6a0bdc04f02f505f6027817c831701ac0c5418980d606220c7c06b031d036e02680da80f7019c03d405b8096016a061c0690185043e034810e821b01a4086426580a20992133c05104cd061e1e883de814308e43cd40478142011a082c063027207ac0c3810484d301441344187830e10c4212441f889e107a017c05f013a065c01780748f2702bc06a4443816e0092196c32d075910b615c8386883b0b443c9440b887a0fe214ec06d05390a66036829888130e441d64299855e0a620bac35d0589020614182c480af10240404005840614ea000c09f033e0002001c04300ad00060218001088e10b40ba800500061f12000c0430802107400043ef800e020420583ee887710ec221416d82ae05b2203c043013201d402a83fd080d10ce1688330830b018c0c2421d84060872218c4490861098602882b1046209821f9c433000e111c1f947cd877e0f6a3e5c1bd03991f261e383ea88a306f40e5405784fa00ac02b44358386082c0f74413882611441fd442f889e10ba1fec44d07f9011e0238434887301b414c407980ce01e221ac02900a510162288404881f10d40db43f7888602041fb840e881b1034040400180a6000406a4419889a10621fac3f50871105e22784168f8702043e183f88f8f019c054807880ef019c03b442188a2108221ec44f0879102e228840a8f8b03540298417089e0fe20c6c451082505ce03581ad031905be0b7800f02e5044603480bd022110d604084350f87113c20447c180a208c41324797806a1e5a0b0c0690221057e0af816107751efe0f383e08f7b0c8c3ddc1e707c51ee618f83de8f6f0efc1f547b587a607941f047b382b200923d8c143023a0d543d7c0c506060bba3d6c3c907d51eae049834c8f530c9c1ef4147828e034409447a783ee07e40e3818a8f4b06ac0c541d5879208140ea47a385920b7a3d0c06d056a08e414e479f80a2098220dc44908351e760468091004905660ac815b07751e6e02882b504c11e6602883df07a209a214ac06d04660a523cbc04b01560a2402d434b86b60acc1a5426380960ac41428262852b0abc14a479585620a14130479385220cba0c4c15d03111e4614883348187030c087478f87860f723c6c2d1065d) (ReplayFast.packedGroup 6 0x1f60d5818880f7118403e808900f601e42178011053501f62308439052e10bc008807c88c30f6422e807888bf10e414b82d304660bca11ec439052e008c11e87dd031d11760078011086b062c0498296886304241a0442f82120cfc1dc81fa87b3021c044818b00460a5a031c05f00c611a40cc847f02d211a21d7c16903310556084815484fb07140ed425d878e0f9a127c22b04b9067e3cd80fe831b02a403d417584921fda0aac2d3067d04ee1b48024821f07ec10d410d82ba10c2067c4df02d213b2057c0af098a0c3425f40af86260c24267401583760eb2004c0af0012005402680cf04ea09dc37f40cf809a012c33a82730cf102be0578434808f046c02340af80120054057827706b2013438040af809a012c00483590ced0026057846d0011021619c810e801302bc004826b012202141628359063a012c24586888013005413b8271015e09ac0488085058a005c0048359063a093c3bf40af875e0314026804b01f610d41ad80af002a09dc13a8788815f0ebc248801505f60314027804d015e04f421a83d9029612dc22f80cf09ae0c5425f82ef07620ee410f81ff03be081424e40cf85f6031406684bf05de0ec41ef40af818a126200ac0af002a09ac048808502e902be00a848904d602440428051015e09fc3f98784815f024404280510fe61e02029c4950529011e0cb8074802b0144029871d075e014402680530dda02bc027871909120054023819f07f210bc20b813b0e3e033c089818d0d6211843fc810d0e3607a40aa418d875e12240298465019f014402686ed015e013c38c804707f60634014826b019e0b6c24182430e41014e0298133009a014437c83af00960314233405384d6024404282c504fa12241d7809f0052014c214427d86a2122404f814500a20ebc2448465023609ac22e86c704fa1b22232c11308c912563ef824e891312540258051075e03141358091002e002424b831d049e12243428665052e0a7c3464497892e1266025804d01f5125e025805106b61a3a24ac051009602441a6868e891709ac245400183a60002236c26b08da10d2246c3c107b90ebe1d7848d092a09d413b827104d611743be4495875e12341358051092a1e0c13e845d0eed1256246827f04f609ac028845d0ef112361d7826b00a2012c00b800909221234139827904a21a12246c491091a1252207c197081d1256028804b0d2209b434544918122012c00b84890cce12343438297053e1a4a246c26b08b9122600487c6875f10d41d7804b09120d640798682891712f412284c8891310d41d7848904e201441ac848a891310d41d783590911122e0798766891309ac18e848301e61d92241c0170012093a1d7c3af0096014433786e101221b8c13f86df06b20d321d7c26b012202141d7827704ea1b943738359058911b600b8009063a093a1d7c04b0ce60134334866d075e11b433580f70ce20bec1ad84ce88db012c339804d027a119e07d835908690ebe1a88434870b119c0a184b887070e141d78382886b09ac21a4465810a1f3a230c4610e160464358446182360454355445d802e002412844598122005c14b445787a6078c1f0440b8456102a047c45708b2079c223845d009e1d4402686fd08b2023c0f2846d03a608643ba445d888e117402680510df2013c379870106f2061c241445d88b2079c027805108f20bec3a78459011e079423681d304321dca22dc051009a012c34a867705f61a3a22cc44708ae0134028876d0ece1bd417d847888af02441a6445388a61d4c3a783750ea9114e229878506ee1e1a229c37906f61e2a223c303088d112e10287ac888f0d4c23e44358122021416243ef8a1e0c3428c415f82be05e21f1c3390f41030606080da87b30134025815101f50a3e09580370251070e03982a68303081410f41038cfe1d04138874281970c8c1f1405d80ba032c25a8499095a017424c808b003605e421a848b0d9a019c356845b00e61a8435e81d304361b12065c05d086a032c1f083d103860d2425884b307361dba065c325086a0f9202ec43503020a3c02e80cb064a0f8c24b808b07a2125410d839b04161d8a065c4350d5a022c03580cb08ca060c10d820b0eb1032e21a808d00d2032c1958103069e1c52065c43507de0f640c1806d00d2032c26d43ef8d5e01b403480ca87b3022c035821b0eb10a3e147805d80ba121a1a3c1970d7d0d161e883e0851f060421a808d01160a3c1a3821b04161d82117c22f07dd0cd600d8178851f10d41f081c3811a01b403483b1069a0d120c0c4350302128c0e184a10e06126c24f806700d20c141648355027a0b84062812708b2045438341c380ce01a434c849083030174255843503021ab422c8103091a12220c0c43500da01a425080cb86860ec4064c32507c5017621a86cd00da01a422b845d08c2070c22c84a7093601742508343093e0b1c1d883b507820c2417f83e707b209541ba837f0949017624d845300ce0174035806902060cd4039828f0d4a1a74090811f0302032c064844b088d129e38184a102061236033806900e61a9a0e1c457094e070c24644a7894e1eda246c20b0ff9118635686a30945117603380690db2123422e870308c6119420e846088bb1a7c351869f07861a5c22e46a38386019c0348149024e03140e6469f80ce01a4248c6d908b1)) (q (ReplayFast.packedGroup 6 0xe1c1f3844b0b0e1f240aa878d086607fc086828d020209f41af836103ee17fc1d98380851b0f1c3e48433051a0cb21c3c38707ce16ca1c3c3e70c2205a43e4843303fe04041cc81f6851b07fc08081b903ed04860118121051a170c1e383eb03fe081413e859e851b112c146864b065e17da146c4ad051a0b9e1c382e701110a36317832f0bc1048630c85af0c1a05a41b183c707d607fc0a9817504fa185c305828d0f2a04821d0c1f503f607fc08083eb07460cc20aac43302aa1f22197c32f0f9101ee1d083ed07de0e5c0ff807a886307fc13e85fa83bb09041b84199878e0f242f6409382d20662044c0d106460bba011c10907b20ec41dc818b03f6003c08680a701260d34011808903ca01e40ee80dd0255024e084809306810f6608487dd07d20d0a147c16903950a3612282a10fee0a340b485ad0b5e042437441218c0e18142d585dd05a605a409042238212088c147808907b20d342184441860a0d4a217c3b30f7d0b6619382de804707ec3f181f6803f007c01182d8852f02241a6412d856e0a5a053c129014e04b21f9c1cb074a0f721f7c2cb0661009603480130049051e06881470fa204b21f4c2b7069900960fb81f900d600920e4c5cd08661722012c1c7039200921f3c29102150f6e3ed83170c4d0e761b2839b0fda0fa203dc17f00f50c86068832105e90e660dc81ca866704040fb42e787620b9c1ef432f83fe09f2085c333065e04041d383a307320fac0bf810a84fb0f4c0e2827c870f0c8c1c34199839e066403784ae84fb07d4086827c841b1fac10683da870f034417a433b86460b7e0f383e4802f005c14c407182d2047200bc07105a6005c24a84a084fb079413e42a5840a1f22151c1690fc10a4e0b48538847f062c1d98387047e04340d781f8831707ec0fb81ad0315005e00b8298847b0eac08e41558202042e0ff81f8802f042c03882d3002e0554146823d09f614840b48363080e04740bf81bb0fd6140211ec10b054614e2090c1bb023b073c16f83708217005c0388155023a137c22c810b05a605540908363077e05a41b8824109720bb2090c3bf05a60a34149851d0676048427f411d802e01c422c82d3067e0404085828d054a047419d823d0a4d04761528293023a101c0bf87eb047a168a152c3bf02431b3c3d783dc823b04842ea4017873a01c40aa82d3023a005c27d81690fee090412282ed0642141200bc07105a60e7408e828d002e16d403982a50482091417683210c11005e03882d3067e005c1ce811d051a0f9c2e98073054a090412282ed064218aa1f3c2d3067e04043d8439d80e20554169833f023a176431085210202005c32f80730fad0e56187864e823b01c40aa82d3067e005c08e82d3072a1f6c18182ed07ce090418687f702d213ca1cac3ef0fb50476146807105a60cfc0808017023a0e741ca82ed04820b3c3fb439d824216c208ec07105a60cfc080839d023a0e541f3c2d305da09043fb81690a65047608e80c5055e117a1cec2d3067e0404146839d0242173a1cec2d3067e040408e80c505de0e5618187da802f0abc14b8023002e004418e8442824301cc152812105bf090406282f285af0c84177418182860602167c1690a510b362228440802b0d8c00a85a0847f05e41c341538736033e1e283e680f704040fc4071853201c403d842f019e142c2df80730c7e05a40b786b8819f10bc03880cf0a0e0a3424c8153073614220a9c50709e205a43f0823f09f9033e038828d047a14b2038c28d085e01c4067851f05be13e2067c0cf08fe033425b40cf847a175a038c28d00e212f4217815300e20a34149851d059a14841e883e103ca13fc0dd80cf03950b3614684a282a70a8c038c071051a12ca038c42f00e213d4066815308ca17620a9c0cd05ae0efc1ca407180c60a3422e8071052613da038c24903d20a3406682a500e2092424c8407073a0e6c249817505c6059c0a982cd059e0fca0f1c1c50fd608341e981e3021a076a22ec2930ba90a8e03982a286770f5403684b10fd60cec22e87fb093e0092151c28d0545122610283ea885f024c217423f87aa127411f43cd83760f341d643db821a09f21b5c1d1039a0eac1d282e306d60f6a16bc2d709121f6a25cc30307b911fe03984b8847f08fc1bf42df82d2092423f852506e20e9c1b082df0a460c0c0c3447f86e20e9c23f82de894712f425187da897b092420382a5032a05d225cc249054912de2eb824905c60b242e344b583fe1eda230c3090626193a21ac16903a10e561ee81cd062a0eac17182bf049216e2149c36507360e5211ec0730545024e21a845d08c20434036823d021204ac04982930f3a0cfc09687a702c60ec406e80ed0292077410c44b384920a82258c1c5041a07da256c16902e912ae0398198886b007c0108434894f0334252c1cd07560b8a232c1870606119211fc23f09410b5e18987da82170b5c085833e89470c2428744a1855e0a5a24fc1c50fdd127611c82b5052d126e0dd82d1075912661b18394871b0e342ca44978cb60c34325444380da0bb4177823308851256119832305d912461e0829a89170c3431944898612193a241c3ab039511fe184851088db067c07e4469819a1f9a233c313060a135a08ec1430239119617083ab0399101e1b1839885370c341ee40478146011a0c4c027080d) (ReplayFast.packedGroup 6 0x4c0468083042e00940f5813d02a9007600e8025818a1b3c237401d88de11cc033801d001601a4093813d004a02ec10f410f81160174035806904320f841d9828f03fa02341a7808b043211cc237847104021d8202ec45700ba022c22b806b00d207e4217810e845f0aa4117428f80da01a41d883428417082c1f5428d822e05120fcc06b00d207e2063c1c1018e073213ec3a9039509a606684ea84cf02dc0424079863a0bd2019c03300f1098601e82ec847f0ac4133423d848a0db2112c31b07bd088e008805a842f0cd404a420f87e210da0f7c02700e9035e05980d683570bec18c41798502098207dc02700a9030618e80ff01f60bbc0f080c082bb05740d58178830b0ad411c8268821b08cc09640ed859a0e7a057c37b06ee1da2048c0290162045404f810703de0152047c281089d014605e8084809f00a40c2404d851602ac025c35902190006223847d0002013402580fb027a0d5a000c091069a013c0268051041e116c04780af0ea21bf43b680ed0e4a1f24000875a841f014425f847d011e119c3ed84d680a311e410b8091069a014404780c501a2083c36784a880a3014402682230de9083e0478091069a11f407681e1070a083c39242238eda0bec3b34217892211f2107c4d701220144026834d0dde0bec39141f1819a1b3a064c0d105ad02be05784cb060a1372023c02d008d02961e981e501910096034806b0116085c0124079814a01e20f7c42107f507b60a7812e838b06f40e241e380d201ac0fd41dd8d6e1cbc0c9872a83931d5c1a38728838b080c0f74199869a0d020c5c18303e10556101821e800b02ec002853c807300e43e3410d85660b1205dc20504161542004c00908e902e610181ec814f02e405d83ba8127083c04a407b857a0b0c3fa4071864a061a011c3250f75005603d8303002a01c4011865f01260ee40dc81cd018a1184177863c81270054038809303321964112864e812701ec00a80710046197c230863c80f7005403880230cbe12343274071802a008c038866300f60c3432a407b802a01c432a8023002a01c4246866280e301ec0cc8071002a12441f3864880f701c400a87db08c2122a038c015004601c41dc83d907ce1972038c015004601ec0cc865d044a195a00ac10d012600542e881c5054617e200ac093077200543ec80a7002a043404981c503720ee4038878f0b4100560ee807b021a024c0e2818b02aa16f42d085cb07860b2c00a415581120a8c2f1410d81260ee40aa87d9012604340e481c50372072c0b482228393055408680930772008c0e385da82ab043404981c500f6055418985e5054616fa0aac093038a01ec08681550445051e168852e80e30d8c038410d8392062c0538363012607140dc83b9021a01c40f18303061a0c5c0a341c9814e024c0e281b9051e07240f1418b8316024a053c02306c6024c0e280a70b4e17241e7818b09361732053c09303720a3a049c093047a029c0cc865b044a194211ec0a70332024c2c5841d0b0104ee1b3813a844b0b443e481ff06660cc2044c1690111029e049807b014e07763ed807a814f15e418485808127024c05381dd061a08f42e383bf044908f61f380a6844b05a41f581ff03ee072c08083ab0661051e2db832101a2051c1778101058e1e42111c78f0b49078e246878f0b3907763ed8092814f07740cc853102d207740cc80930fb60c3424b83db014e1fda0eec093077e07741ee830d062618ba0eec093021212d40fb41c9861a0c4c2dd410d821a072414d85c28393055418682a30bd1071e0b4810b83a2072c06283a903ba0bca049c10b065601ec01183a102fe024c08081c9066205a416383a70479024e0fb81ff0f920fac2e483a50125042e0e381090215071e03d802303ee06640ff87c90c99066616983d8821b0f041e185e88217008c2c640a784820c8203dc023014e1904331810d077206e41db81c7038a17f41e481990cba0b2c085840900f5066633181090686054c330849d047d043605380230c82198c086865d021601ec1c8828d0cad043608481f703fe1f2432b40a78046029c08685db0b9a0d8c085828d0b910436011859b095a0432053c0a703170ee41ec40a78212062c00781f703fe043405380c5049205961f583a305c50436011864506c6043431d810b051a18d2086c023021217040b486450fc2179c0e281fb03160e7408681650c860f541c0415582d20fca08ec3890b2102263fb82dd03a1008e011858f004602242e881690fc217e419786508113088c1b180230112078c0aa841d0b8a17ac0b483c903760a441d684bd058e0474318415586c6172c32385f302d20f1c0dd83ad02aa0b2431b4089804602241e9827d03fe1f242e2816902ea1fdc31882450f7218a2044c02304460d8c0cc80890b8a0a942d040898046088c0b480890fc210742f541998c26183c2ef83c70935022615185f28047008c0f1808903320cb20aac1bb06be0b1c08e40898046088c044839903c608940aa439987ce0e642e184ad0c5d0e662bb8249070f0c143d1435f83760f3c1d64223804604241ec83b1077207dc0fd822307c10cb61f5822583fe0482044c7bd076202220aac7c90f5a17ba090c1e70449008e011812102aa0cb41f38655089610c43e4432d8c920f1c1f581ff040a09f42fa41558c3e0f9c30a41218242))) (q (q (ReplayFast.packedGroup 6 0xd4420d83f101ae077438681250e2d020e115826d04b20ab43a6406b81c61d1a02ec7a50e91004e00980fc80af037c33f402f82f21d0a013c0eb0e2d007e13b874a80031d34055867f01521af401380970002007c0818055003e1d0c15687490e7a068c055867f008602a435e805f015a1c5c04b83f9005e015c098870c803f007c3a380010e8202a435e82830142011e14f8744803f1d2405580a90d7a02b438b80010e8219fc013827b011a007c1fd84050e7a021c017870d022e030c0ab873a805f0fec20283f900021d0439e81a3015619fc02180a90d7a017c0568717012e00bc03580570e7e04cc378829f0e8a0ce402881110226030c0f9873a805f0ab4155874307c61d1200fc3fb080a1cf43938047005e1b7414f8113022e1d1438680b7010a1d22000c73d034602ac33f804301521af4013805f015a1c5c04b81790e860ab410f874704ea02341fc83fb080201ac02b840507ea1cfc09881330e921c3437880010e4e00bc0cb813f0369000605580ad01fe02f405580ad0106067c05f81d900ba08d40ad815900020cdc00f421f8e920d6414b421b826a015a10bc2050a7d0846195834884170a4c2cb4201864615a20fcc323030d07962b382030aad077e148873683b703342bf41d78b82033427d41cf878e0d543ea83ea839b05a41b741b186221e8a0d7c361079905ee1e3820a82e309bc0b8400f801e05ea0ccc2430f4505de27780730a7105ce2e085c9060a174a06cc0d90b261624182857e829b079412282430c81052e0a5837706f21daa0a5c74306ea1d320a3c7270d7a065439d412f8ed61d341bc87708017002c3e640d184ca08ec17640a782ee029a061c099035d02fe0eb80be818301240cc406b814601aa04ec05f013902263cb80c08017052c15f80890016005406187b68017052c0a68089002a002c0a3832101a205243e8812e829b052c15f8172828f021c0a6821b044d030e0058004811306c4181808901860f0c26f85350a6e06ec1b181cd0d520eb4062852d0fbe051c29841b181121e3c061c00b0a4d0226061808902960afc151821f0b1d030e3c7808983621f6c00583030112030c0e7412b83f604043c840c389c215240b48363025612ac0e5837103a214ec0bf81b9048203140fd82f104a6030a044c00b011215220e7c00b0a8106c6005854c829706c40a5856f054614aa0d8c1cf0362076c08e822283b70e3c0d882790a6a070c27641b18f1e0e3c0d841cf84621f6a0d8c00b0a91052e005853f071e152208ec0d102960c7417a8039025d002e0e781b1001604720e7c00b057e05da0d8c5830922163a08ec11d09220e242c2417783f2085c0fc856e82e703643ed413b84d215e2020c2bb0275002e0e782bb008205dc005813b8582025206cc1730aea0c342bc4041896a0e0c10081cf07aa0a0414282c1045e0afc00581db03be0364070809507020da409d81b1031e00540c6816f008107be1088094839f073c3ed82230ad612442b641cf839e0c740e7823d07aa0dfc22682d503dd08f61da8367047a094417641cf839e096c3d241cf84b60f5c1948231049a073a118c2310ad60c242b4425b87aa096c0bb800b05860af404a41cf839e1dea12dc38307020d9c226423d84c20bba118c38f062a15ea117c25f0705088e18b838f0729087e18685828077053c1134001800200ea09dc00102750176000805c81270004049407b800201ea10cc001082502560008094842f0e242b841e58c4a0924316400983ca1bda000c001057e0022053c5730b2e0e2c2cc403b814e0ba401d421383221aca0f2c77305f61dd20b9c30906261602065c1e507a6032a03ec07d02e6076a100c3b3076e0e020f7c23105d90086010801101a5036e214841901ad02fe05f80da82a304c40f7409182620242060c151018107d614181f481f7026407d41fd81521f4a0fcc38f071907d6158817c807700ec3d941ef81360a3206bc13701ad06be0c981ee813b0274207401b84de006a0d2c38b06c208f20bec35d034905760ae817d035e07d20f5c27d06dd05c6024817083bb04cc0a2406f80de064c0e441cf8ffe073c121856e839f09243ff41a18162013a0ccc065045d05c600d82ad07ed04ae0de81690316060c1d78119039d049e06682e481ef028c07b41238f8e0044250410f84d60282036c0ab00d903de0d1840c81770adc19c829c811b027c02a408b85060282036c2850446098a035c1350342015a033c2390849017611a87f0803708ac12d4019859e158a009c03500b5002e240806b090a006c005817108d6004c036806702d20a440ee40138116004c365800b0032034c03480670255004e04580130176052c068805d011902ee04580c50032002c069870308c604f424780730245022e04580bb021e1c0c09e801301ee0d5424684d0821f01b4034835b068103de07b83090626134207bc4c1061a131a05dc08b027a02ec26c80f706aa136207bc4d5002502ee00984cd07820f7418782bf0975023626187da811711ec0338069024e1154381808b019a11da045c703002611dc045836b09a5022e164830905c10176046806d00d20662012c3d10f51007610187c88027121c3da805d0116043c239846f003a11540098471004a0864102806700d601a40fe869b076603dc1ef4013811601740f482130d9a11cc237801d08aa) (ReplayFast.packedGroup 6 0x180a04dc00b0ca50266005861c812f002c27740958016146a048c00b09f5023e0058592811b002c2e0408b8016174a044c00b0b69021e00585a8810b002c30040838016140a040c00b0aad01fe00585c880f3002c29c40778016159a03ac00b0a9d01be005851280d7002c2bf4069811201e2033c00b0b3501961c5802880c7002c124859680c30b4c026405f867a013202ec245005101660e886cf0035015e0058588809f08740c880b8809b015c2af804f009a05240f3822880af112c02787b50a89015613e837080a3091402a404d80a20134005858d014a112c2a24055857e00a2029c2470051014602787b509d20134028844b0be501460c08544809b157c026804f80161632026c4570016163416f8325009a013c028864908d2145a028c33b0c71013e19d8577009a0b6401482df0606091c09381b10a19013619d85150be607c42bc403f839200fc10986c2809705a40f5404780c605c2003c063000d010e18d82de807f072403781950e5900f619282de8073159c27781430b2500de15c8798806b0f2c1e7854a805700ac2a3403386160d4a017c361039900b60b48450805714f40a184e0805315ac01687c9005600a40ff821702421562016c7b5005100ae014802b0f6a14fa015c02b08961562015c02900560c942b5856d09ca00b42348568805b00ac01482db040100ae16f8029801615ca013c5c103ae1292010c2430ad5007e18381988037149c0b4854880070d941cd8002802714e42cd818b0aad000e0c1839680030004057812e8003000402b87168003004c3a2800105561d32000c74d00021cfc09a80130e8a019400186dd0352006c3a080210d7a00b404d801f004e010c014401f80361d0400f87470e92023c3a182730e9500a63e1808c8043006c01c87408037007c3a380010e7e004c3a28065026a06a400d867f053e00cc35e401b808609ec04f87c30055000600f813d000603fc3a680210e9200041598219003e1cec0d380130e8a0e4c00186dd0e8e1d0416e874b04f2006c3a1828505ea188a00dc01b06ea03b2010c027003e1d1c0108275005d008604f80030dba00a43a480010566086404683fb080a00e435e811b00ea00fc0a3401f8e92007c000804a803f0a1c0098745003e1d0c1548741051619fc3a5809f0296102a00fc00105720d64040401380421c5c009808b003d008600186dd008e1d040188013055e07d40be874304d60a2c3a5874d003619fc21d840300b1004e3a48013002204b2009c10d0e820adc00186dd012e1c3405880130d7a1d1c000807702261124208841f00421c5c21c832b020e01fc09b804f0de2039433f402180061b743a380970e1a02c42248415006d004e3a48013010e1c32009c0130e2e000c36e811b006e105401040138e8e000c36e80350cfe0264026874304ea03ec028870d0232068401e80130e8101463a483390695013601a87490cfe08e4087804c806b019c00180350e861d1c07286f104da1d2c3a180030dba04f417d80510296093a028c2dd087e10ac1ab8318807f009c0c4873d007e064c0b6873a809b03ec3d080bb065600f43864047846604b43a4403d80061b7408c80b107f20fec20f8405020e000c36e8119000204e43a4873f056e020a00fc01f007a19fa00fc0470e86007c1fc843d009a1d043a5801b0e99013611980bb0e91007e04f80030dba00a43a1801f00a9011e00186dd0e1a02c408a8131007a19fc014809f008e10a421383fd0842015408380130205011e01e867f013e000c36e80290e1a04c408a82af000205141a882c504d601541fe8036807b01343a4402180061b7408a80b10e8e0084224867f006b00d43a040378e7a000c36e80b10262108c083832b0e9a00dc3d08742806f04c40308049055a03da01ac233006a0a24029402180061b7404f81a10e921d0404782950e860cac13a809080270cac14a4003806e1d0c158803d0f3e00dc3a1801300d6000c11d82ed004100f615f805c805700ac046403780261d0400180010f8a1af4023800100061f1435e806b0e8e01741a880370de20bec3a4835b0e2e00f4133870c807b036c0a8403780d61d1c00987410006037c33f874900a202b2009c06b000601741a8800102f21d0c02481fd0d7a017c01b8745055200f4009867f01f602641fc83ff07e21d24159835b0e2e11b40a8870d00d21f9404a81ef0336086c39f403d82f21d0c035874704ea009a01bc1790e8601ac3a387970cfe09d403587970cfe000c0fe86bd02f21d0c01e874701f60fe41ff841707e210ac01b82db01a602d405b86f10e1a0bec06b403780d61d1c001805d06a206ac37880b501ba1d24042870d02a21c5a001c0030d7a000401b40278f2e19fa001c0570e2e009c33f80030e820174054874705d60a1c12640a98132044c1a8800102f21d0c13a80fb07f60ffc20283f1028a04d43a4873f0566020e10c873b01861cf2035c05d06b21d2202bc05d06b61d22013c0030e82004e00080f10512037c07580128007000c04c809b004e19fa001c05d00ae1d1c03586f101e2044c1a8867f06ba1c5c0ee842907fa000c3a5406b80d6015e04186f10152015c056c70d00ba0d4413d80fb07fe0fc40a880dd0e2d02a614f8745012f1d24043c3390531020e04182fb012d020e043843f0106025e3a1829f093a1d12043c11300ba)) (q (ReplayFast.packedGroup 6 0x5e17e82f70dfd005601c82c9005100461ba83c506e6004401c8041008e0ec401582ec802300a416482ff060a0afc01940098736112c01e400783760752000c0e9000100160708000800703bc000c00f0022001c01780010012000c00b8015006e001411f801a802f00b40034009800e008c024804b000e0c0c00b800900a60b92025c049000e0c0c00b80cd09ce13b402987a2809300bc003401b80361a0200cc0a10f26017a006c00d0031000e3f48002800b003400240478f72000a022c3df0005010e1e9800280830c7c001403f801a186a01ec00d0c3d00ee0068562807300342ad4037801a0852019c00d0ac100c60068564804b0094001402f864e000a016c023049900a6006855c8027000c03082ed0496061c01b81850025009e39c867d01561cd2011c323000500863e080d0803f07e4001401d80e2000a00bc00d0ab6112c2a0800f8f6a000a006c00303ce000c00f8003001e0b64008800d0afa15ec2968065005d0036001800d05b2005c00e400d8042003436740218006003c01e82df06060084011800d0af20b2417040238042005c00780230a8211a4270402388ae000a00ec00305be0c0c00e40218006007e00782d9002e0b7c18184e70aea0084093400d801a005c007813a803b1e8c234805309d9005e0a4822880230d14001400f8676000a005c003017e034a000c001000500263678548800f0f94001c05700060024011801d0101000e00580270006002c02b802305a20cc41e3800f060202cc3c6801f041208140228169086a01540e58031045a06fc00380d4800700440308029019200a415f80170006002c0088061038d00a6014801f002e02c2014c00b005205a402e8054805300240058027815a009a011c01700ed003e005800f0012008c0148011013e05a412a81c704ba07ac1d883b506ea010a014c023005a002a011c017001e00240448087003a01fa007c01f002e002c0078089040e082400b80910112031c013816702d6008c014822102820304150402980920a9c15082a90139008e00b8022804f005c02a802380a2000e045800306ad003e00f800b0022008c03781690052072c03d878d083a07040df829f001e04141d740238016005c0e1805100e6007c011811f02720d5c04c809b040e08840d9825d008e012a011c0170071007e3e48056802f005c03380b5001601443fb40178022008c01380b502de007c0198067002e00fc3d5821100c20d3401d83b3076e057c216403f83be004a01dc1e30f56010200bc3e9002d00ce03a801f804605bc019807907aa07840c6803f041a007a019c0b5002a1144040402980c2042a013c0570066023a011c0b702a6019a009c06100bd00460098023002a009c00881e100e9008e008802700460784014803b0fce01aa014c08f0027004c0048028802700a4008814f009a04a40808012809b009c079802702de02d415f80ef01520934398867b00da1cca014c2bf002205bc05a800d0152093436d8237015e1ad2013c011004e0034034402780ae004404780d9039d004603b8011004e01340de84510052013c046402988a206f401487a3009e02f2014c04f00fd009e00880290012009c04240298022013403584a700520252013c0630aa900460358077004e07a41a8804d0406020c0b280cd002201f2041c00b06a2044c228816900fb06f40aa821d038a02e40518131033a06dc1078144804f002c01380090101009e026805502d2009a03dc16900a901a605a81d080c7110404f4011810600440de804e809b018c035401188a200440e8403b8d9e0292014c44100dd006e3ae80290ebd006600c844b0035007e03e8163031d004604180cd0109003e24183308013005401d8009009a0ee400f800f025a00443e386d2809b00240fb81fb035a01ea01dc00b00ce00ec1488169080e072c0bf83ab037204aa01dc01500ce002c05a8175023a0232006c069001a00f4011c0bb012d0036062814f02520404356800d00760b0c15e835901260b7c009400d829e03140f687c7001a048c15e82c302520404356803b0126013402f83b10046004a034c0c500d1010e1bf80b6805700ac120800b016a0152015c043048200ac061828708960b7c06582e705be138c153835702361b3a065c44b0ac1030e01580bf8186019419d80be8187112c19d85628057032c01582df063e034a015c04305ce151c0158356814f01841774043857e029c0218225077a0f4c06180d38a9601942a440c3817e01942448562817f112c2b2402984e200a2055c275005101b613f802880b7095c014404d8656058200fc33f0099003e1a1804c8013042402640038122050c0444001817e034c03687b5018600041ef83e50766003c15f80e7000605743d284528007085400287a50012000a007c7b501a6030c00083e501de1e5c1ef83b105e20ef405f83eb0052003c2ad801f0ab9003e10281a50a91000603680ab051603e402d800f0001034e0c380f90689030e05f85650f6a00d62a582050b0a00d41f540038a5e154c0018586817f0b7c07c80f50451001e20d800680eb01d4040817b00ad00ce01980288017002c2cb40bd801605ca05dc00b03b500e60058038804f002c01340138016004a05bc00b0b3102d6005820a8163002c0f240af801605da056c00b052502a6005814c814b002c2f8409f8016) (q (ReplayFast.packedGroup 3 0x1c00e844b000900060008034800f000c003803b057e00e41248029004a000c01c8001070e00fa003c007003a00040184007806600ec001803900a60e1c01440018002033a001c01f000e0024011800305dd0026004800b00460082005c00f0046002c006816f004d0026020800705de011402180c500b1001e1d88023008900162a085470882150a000c00f00020e6c2a640018896001c1bd8377078a0dcc3d681d300020c040144001802a0b1c014801305a2006437d80050002029a003c007001200440328361078a00a402d837c8023002400881af002700a416882c9007201040538013000a005c3c182f90df5) (ReplayFast.packedGroup 0 0xe003c000800f0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12563 : (runProg 6 (evenMask 217) (s12563,get4 s12563 0) p12563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h46 h47 h63 h64 h76 h79 h84 h90 h102 h104 h107 h116 h117 h118 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u118 (R u104 Z2907 104) 118) 120)
  have u88 := (R u120 (R u118 (R u104 Z2920 104) 118) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s12563 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1554,Z3357,Z5549⟩,⟨(R u7 Z317 7),(R u104 Z1845 104),(R (R (R Z4168 u20 20) u84 84) u114 114),(R Z6839 u28 28)⟩,⟨Z599,(R (R Z2215 u47 47) u171 171),Z4964,(R (R Z7290 u47 47) u116 116)⟩,⟨Z1028,(R (R Z2661 u116 116) u119 119),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z7827 u47 47)⟩⟩,⟨⟨(R u65 Z32 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3443,(R Z5641 u114 114)⟩,⟨(R u7 Z340 7),(R (R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54) u166 166),Z4340,(R Z6907 u28 28)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u76 Z2283 76),(R Z5045 u114 114),Z7461⟩,⟨(R u7 Z1137 7),(R u57 Z2939 57),(R Z5215 u86 86),(R u7 Z1137 7)⟩⟩,⟨⟨Z87,Z1712,Z3649,(R Z5777 u114 114)⟩,⟨(R u65 Z428 65),(R u120 (R u104 Z2075 104) 120),(R Z4556 u107 107),Z6973⟩,⟨Z772,(R (R Z2345 u110 110) u125 125),(R (R Z5092 u20 20) u84 84),(R Z7589 u28 28)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u57 Z3021 57),(R Z5275 u86 86),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1813 u107 107),(R Z4088 u107 107),(R Z5855 u114 114)⟩,⟨(R u76 Z575 76),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4906 u20 20) u84 84),(R Z7155 u47 47)⟩,⟨(R u65 Z853 65),(R u57 Z2509 57),(R (R Z5120 u20 20) u84 84),(R (R Z7738 u28 28) u47 47)⟩,⟨(R u76 Z1426 76),(R (R (R Z3119 u116 116) u122 122) u128 128),Z5465,(R u76 Z1426 76)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u63 Z1563 63),Z3382,Z5596⟩,⟨(R u71 Z322 71),(R u104 Z1857 104),(R Z4196 u86 86),(R Z6860 u47 47)⟩,⟨Z635,Z2245,Z5016,Z7298⟩,⟨(R Z1070 u86 86),Z2668,(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z7849 u47 47) u116 116)⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1658 u88 88) u94 94) u128 128),Z3471,(R Z5673 u107 107)⟩,⟨(R u104 (R u71 Z364 71) 104),(R u7 Z1990 7),Z4362,Z6923⟩,⟨(R (R Z701 u94 94) u110 110),(R Z2289 u107 107),(R (R (R Z5060 u20 20) u84 84) u86 86),(R Z7502 u28 28)⟩,⟨(R u7 Z1149 7),(R u57 Z2946 57),(R Z5233 u86 86),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u38 Z1729 38),Z3823,(R (R Z5790 u107 107) u114 114)⟩,⟨Z447,(R u57 Z2086 57),(R Z4566 u114 114),(R Z7020 u116 116)⟩,⟨(R u76 Z796 76),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z5096 u20 20) u84 84) u114 114),(R (R Z7594 u28 28) u47 47)⟩,⟨(R u121 Z1280 121),(R u63 (R u57 Z3031 57) 63),(R (R Z5283 u86 86) u107 107),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z1817 u107 107),(R (R (R Z4123 u20 20) u84 84) u86 86),Z6731⟩,⟨(R u76 Z582 76),Z2171,(R (R Z4913 u20 20) u84 84),Z7173⟩,⟨(R u26 Z882 26),(R u121 Z2548 121),(R (R Z5128 u20 20) u84 84),(R (R Z7752 u28 28) u116 116)⟩,⟨Z1447,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z5473 u107 107),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1590,Z3412,(R (R Z5621 u107 107) u117 117)⟩,⟨(R u71 Z329 71),(R u38 Z1879 38),(R Z4228 u86 86),(R Z6867 u116 116)⟩,⟨(R Z651 u79 79),Z2253,(R (R Z5025 u107 107) u117 117),Z7337⟩,⟨Z1077,Z2731,(R (R Z5173 u20 20) u84 84),Z1077⟩⟩,⟨⟨(R u1 Z44 1),(R u65 Z1689 65),Z3522,(R Z5754 u107 107)⟩,⟨(R u1 Z392 1),(R u104 (R u71 Z2010 71) 104),Z4404,Z6939⟩,⟨(R u7 Z707 7),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R Z5065 u20 20) u84 84) u86 86),Z7542⟩,⟨(R (R Z1177 u88 88) u119 119),(R u121 Z2956 121),(R (R Z5241 u86 86) u114 114),(R (R Z1177 u88 88) u119 119)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1761 u102 102) u114 114),Z3868,(R (R Z5798 u107 107) u117 117)⟩,⟨(R u76 Z479 76),(R u57 Z2095 57),(R Z4596 u107 107),(R Z7058 u28 28)⟩,⟨(R u76 Z803 76),Z2454,(R (R Z5102 u20 20) u84 84),(R Z7627 u47 47)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z3046 121),(R (R Z5294 u86 86) u117 117),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u38 Z265 38),Z1822,(R (R Z4136 u20 20) u84 84),Z6744⟩,⟨(R u76 Z587 76),(R Z2186 u122 122),(R Z4927 u86 86),(R Z7217 u28 28)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5133 u20 20) u84 84),(R (R (R Z7768 u28 28) u116 116) u119 119)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z3323,(R Z5479 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1604 u79 79) u127 127),Z3425,(R Z5628 u117 117)⟩,⟨(R u7 Z335 7),(R (R Z1921 u102 102) u117 117),Z4316,(R Z6891 u28 28)⟩,⟨Z657,(R Z2264 u12 12),(R Z5036 u114 114),Z7416⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5185 u20 20) u84 84),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u65 Z68 65),(R u65 Z1698 65),Z3550,(R Z5762 u114 114)⟩,⟨(R u65 Z421 65),(R u71 Z2021 71),Z4462,(R Z6956 u47 47)⟩,⟨(R u7 Z719 7),Z2336,(R (R (R Z5071 u20 20) u84 84) u86 86),(R Z7562 u116 116)⟩,⟨Z1235,(R u121 Z2963 121),(R (R Z5252 u86 86) u114 114),Z1235⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1787,Z4064,(R Z5817 u114 114)⟩,⟨(R u76 Z522 76),(R Z2131 u107 107),Z4624,Z7073⟩,⟨(R u65 Z845 65),(R u104 Z2485 104),(R (R Z5115 u20 20) u84 84),(R Z7643 u28 28)⟩,⟨Z1386,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5301 u86 86) u114 114),Z1386⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z1832,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z6762 u116 116)⟩,⟨(R u76 Z592 76),Z2193,(R (R Z4933 u86 86) u117 117),(R Z7275 u47 47)⟩,⟨(R Z964 u84 84),Z2623,(R (R Z5150 u20 20) u84 84),(R Z7801 u116 116)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3351,(R Z5490 u117 117),(R (R Z1497 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z1557 63),Z3359,(R Z5557 u107 107)⟩,⟨(R u71 Z318 71),(R u104 Z1849 104),(R (R Z4170 u20 20) u84 84),(R (R Z6845 u28 28) u47 47)⟩,⟨Z609,Z2242,Z4977,Z7294⟩,⟨Z1032,(R (R Z2662 u116 116) u119 119),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R Z7828 u116 116)⟩⟩,⟨⟨(R u65 Z33 65),Z1638,Z3445,(R Z5668 u117 117)⟩,⟨(R u7 Z342 7),(R (R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54) u166 166),Z4344,Z6919⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u76 Z2284 76),(R Z5047 u117 117),(R Z7471 u47 47)⟩,⟨(R u7 Z1139 7),(R u57 Z2940 57),(R Z5217 u86 86),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u38 Z1723 38),Z3651,Z5781⟩,⟨(R u65 Z431 65),(R u120 (R u104 Z2076 104) 120),Z4560,(R (R Z6982 u28 28) u88 88)⟩,⟨Z774,(R (R Z2346 u110 110) u125 125),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z7590 u28 28)⟩,⟨(R u57 Z1248 57),(R u57 Z3022 57),(R (R Z5277 u86 86) u107 107),(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1814,Z4092,(R (R Z5858 u114 114) u117 117)⟩,⟨(R u76 Z576 76),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4908 u20 20) u84 84),(R Z7156 u116 116)⟩,⟨(R u65 Z854 65),(R u57 Z2512 57),(R (R (R Z5121 u20 20) u84 84) u114 114),(R (R Z7740 u28 28) u119 119)⟩,⟨Z1427,(R (R Z3120 u122 122) u128 128),Z5466,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u63 Z1566 63),Z3384,Z5609⟩,⟨(R u71 Z325 71),(R u104 Z1862 104),(R Z4200 u86 86),(R Z6861 u116 116)⟩,⟨Z644,Z2247,(R Z5017 u117 117),Z7300⟩,⟨(R (R Z1072 u86 86) u117 117),Z2669,(R (R Z5165 u20 20) u84 84),(R (R (R Z7852 u47 47) u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z39 1),(R u1 Z1663 1),Z3472,Z5691⟩,⟨(R u104 (R u71 Z367 71) 104),(R u7 Z1993 7),Z4364,Z6925⟩,⟨(R (R Z702 u94 94) u110 110),Z2295,(R (R (R Z5061 u20 20) u84 84) u86 86),Z7506⟩,⟨(R u71 Z1167 71),(R u57 Z2947 57),(R Z5235 u86 86),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1740,Z3824,(R (R Z5792 u107 107) u117 117)⟩,⟨Z458,(R u57 Z2089 57),Z4582,Z7037⟩,⟨(R u76 Z797 76),(R (R Z2451 u79 79) u127 127),(R (R Z5097 u20 20) u84 84),(R (R Z7595 u28 28) u116 116)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z3032 57),(R Z5285 u86 86),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1818,(R (R (R Z4124 u20 20) u84 84) u86 86),Z6733⟩,⟨(R u76 Z583 76),Z2177,(R (R Z4914 u20 20) u84 84),(R Z7178 u28 28)⟩,⟨(R u26 Z884 26),Z2576,(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z7753 u28 28) u119 119)⟩,⟨Z1461,(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R Z5474 u107 107),Z1461⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1600 u79 79),Z3413,Z5625⟩,⟨(R u71 Z332 71),Z1908,(R Z4233 u86 86),Z6870⟩,⟨Z652,Z2254,(R Z5027 u107 107),(R Z7353 u28 28)⟩,⟨Z1079,Z2735,(R (R Z5176 u20 20) u84 84),Z1079⟩⟩,⟨⟨(R u65 Z62 65),(R u65 Z1692 65),Z3524,(R (R Z5755 u107 107) u114 114)⟩,⟨(R u1 Z398 1),(R u104 (R u71 Z2012 71) 104),(R Z4408 u117 117),(R Z6949 u28 28)⟩,⟨(R u7 Z710 7),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R Z5066 u20 20) u84 84) u86 86),(R Z7544 u116 116)⟩,⟨Z1196,(R u121 Z2957 121),(R (R Z5243 u86 86) u117 117),Z1196⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z1764 u102 102) u114 114),Z3914,(R Z5800 u107 107)⟩,⟨(R Z491 u90 90),(R u121 Z2115 121),(R (R Z4600 u107 107) u114 114),Z7059⟩,⟨(R u1 Z817 1),(R (R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64) u176 176),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z7630 u47 47) u116 116)⟩,⟨Z1358,(R u121 Z3048 121),(R Z5296 u86 86),Z1358⟩⟩,⟨⟨(R u38 Z267 38),Z1826,(R (R Z4140 u20 20) u84 84),(R Z6745 u47 47)⟩,⟨(R u76 Z588 76),(R (R Z2187 u110 110) u122 122),(R (R Z4928 u86 86) u107 107),(R Z7224 u47 47)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z2613,(R (R Z5136 u20 20) u84 84),(R Z7779 u47 47)⟩,⟨Z1487,Z3325,Z5481,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1605 u79 79) u127 127),Z3427,Z5633⟩,⟨(R u7 Z336 7),(R (R Z1922 u102 102) u117 117),Z4332,Z6892⟩,⟨Z663,Z2280,Z5040,Z7427⟩,⟨Z1129,(R u63 Z2836 63),(R (R (R Z5188 u20 20) u84 84) u117 117),Z1129⟩⟩,⟨⟨(R u65 Z69 65),(R u65 Z1700 65),Z3613,Z5766⟩,⟨(R u65 Z422 65),(R u120 (R u104 Z2062 104) 120),Z4484,Z6959⟩,⟨(R u7 Z722 7),Z2339,(R (R Z5088 u20 20) u84 84),(R Z7568 u28 28)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5268 u86 86) u107 107),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R Z190 u84 84),Z1788,Z4068,(R Z5819 u117 117)⟩,⟨(R (R Z545 u79 79) u107 107),Z2136,(R Z4636 u117 117),Z7087⟩,⟨(R u65 Z847 65),(R u104 Z2489 104),(R (R Z5117 u20 20) u84 84),(R (R Z7727 u47 47) u88 88)⟩,⟨Z1389,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5308 u86 86) u117 117),Z1389⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z1833,(R (R Z4160 u20 20) u84 84),Z6798⟩,⟨(R u76 Z594 76),Z2198,(R Z4935 u86 86),(R Z7276 u116 116)⟩,⟨(R Z967 u84 84),Z2632,(R (R (R Z5151 u20 20) u84 84) u114 114),(R Z7812 u47 47)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3352,(R (R Z5495 u114 114) u117 117),(R (R Z1498 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z1560 63),Z3373,Z5588⟩,⟨(R u71 Z319 71),(R u104 Z1851 104),(R (R (R Z4176 u20 20) u84 84) u117 117),Z6856⟩,⟨Z620,Z2243,Z5000,Z7295⟩,⟨Z1044,(R (R Z2664 u116 116) u119 119),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z7830 u47 47) u116 116)⟩⟩,⟨⟨(R u65 Z34 65),(R (R Z1655 u94 94) u128 128),Z3446,Z5670⟩,⟨(R u71 Z361 71),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z4352,Z6920⟩,⟨Z679,(R u76 Z2287 76),(R Z5052 u117 117),(R Z7483 u47 47)⟩,⟨(R u7 Z1143 7),(R u57 Z2941 57),(R (R Z5218 u86 86) u117 117),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u38 Z1724 38),Z3729,(R Z5784 u117 117)⟩,⟨Z440,(R u104 (R Z2078 u102 102) 104),Z4562,(R Z6992 u28 28)⟩,⟨(R Z780 u12 12),(R Z2347 u125 125),(R (R Z5094 u20 20) u84 84),(R Z7591 u28 28)⟩,⟨(R u121 Z1274 121),(R u63 (R u57 Z3029 57) 63),(R (R Z5278 u86 86) u107 107),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1815 u107 107),(R Z4108 u117 117),Z6724⟩,⟨(R u76 Z577 76),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4909 u20 20) u84 84),(R Z7168 u116 116)⟩,⟨(R u65 Z856 65),(R u57 Z2518 57),(R (R Z5122 u20 20) u84 84),(R (R Z7745 u28 28) u47 47)⟩,⟨(R u76 Z1430 76),(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5469 u117 117),(R u76 Z1430 76)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1580,Z3385,(R Z5617 u107 107)⟩,⟨(R u71 Z326 71),Z1871,(R Z4216 u86 86),Z6863⟩,⟨(R Z646 u79 79),Z2248,(R Z5021 u107 107),(R Z7322 u28 28)⟩,⟨(R (R Z1073 u86 86) u117 117),Z2674,(R (R Z5170 u20 20) u84 84),(R (R Z1073 u86 86) u117 117)⟩⟩,⟨⟨(R u1 Z40 1),(R u1 Z1666 1),Z3505,(R Z5696 u114 114)⟩,⟨(R u104 (R u71 Z369 71) 104),(R u7 Z1996 7),(R Z4388 u107 107),Z6934⟩,⟨(R (R Z703 u94 94) u110 110),Z2313,(R (R (R Z5063 u20 20) u84 84) u86 86),(R (R Z7512 u28 28) u88 88)⟩,⟨(R u71 Z1169 71),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5237 u86 86),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1759 u102 102) u114 114),Z3854,(R Z5794 u107 107)⟩,⟨(R u26 Z459 26),(R u57 Z2091 57),(R Z4592 u107 107),Z7055⟩,⟨Z798,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z7596 u28 28) u119 119)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z3033 57),(R Z5290 u86 86),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1820,(R (R Z4130 u20 20) u84 84),(R Z6738 u28 28)⟩,⟨(R u76 Z584 76),(R (R Z2183 u110 110) u122 122),(R (R (R Z4915 u20 20) u84 84) u114 114),Z7195⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5131 u20 20) u84 84),(R (R Z7763 u28 28) u47 47)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z5475 u107 107) u114 114),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1602 u79 79) u127 127),Z3415,(R Z5626 u114 114)⟩,⟨(R (R u71 Z333 71) u79 79),(R Z1919 u102 102),(R Z4236 u86 86),(R Z6878 u47 47)⟩,⟨Z653,Z2256,Z5029,(R (R Z7359 u28 28) u47 47)⟩,⟨Z1082,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z5178 u20 20) u84 84) u114 114),Z1082⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1694 65),Z3545,(R Z5759 u107 107)⟩,⟨(R u65 Z415 65),(R u71 Z2016 71),Z4416,Z6951⟩,⟨(R u7 Z713 7),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R (R Z5067 u20 20) u84 84) u86 86) u114 114),(R Z7550 u116 116)⟩,⟨(R Z1203 u20 20),(R u121 Z2961 121),(R Z5245 u86 86),(R Z1203 u20 20)⟩⟩,⟨⟨(R Z163 u12 12),Z1765,(R (R Z4052 u20 20) u84 84),(R (R (R Z5803 u107 107) u114 114) u117 117)⟩,⟨(R Z514 u12 12),(R u121 Z2117 121),(R (R Z4608 u107 107) u117 117),Z7070⟩,⟨(R u1 Z823 1),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R Z5108 u20 20) u84 84),(R (R Z7631 u47 47) u119 119)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u121 Z3059 121),(R (R Z5298 u86 86) u114 114),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨Z268,Z1827,(R (R Z4142 u20 20) u84 84),Z6760⟩,⟨(R u76 Z590 76),(R (R Z2188 u110 110) u122 122),(R (R Z4931 u86 86) u114 114),(R (R Z7254 u28 28) u47 47)⟩,⟨(R Z938 u20 20),Z2619,(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z7791 u47 47)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3326,(R Z5482 u114 114),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3428,Z5636⟩,⟨(R u7 Z337 7),(R Z1923 u117 117),(R Z4334 u107 107),Z6901⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u76 Z2281 76),(R Z5042 u114 114),(R Z7437 u88 88)⟩,⟨(R u7 Z1132 7),(R u63 Z2840 63),(R (R Z5213 u86 86) u107 107),(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1703 65),Z3642,(R Z5768 u114 114)⟩,⟨(R u65 Z424 65),(R u120 (R u104 Z2064 104) 120),(R Z4490 u114 114),(R Z6961 u28 28)⟩,⟨Z758,(R (R Z2342 u110 110) u125 125),(R (R Z5089 u20 20) u84 84),(R (R Z7578 u28 28) u88 88)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3018,(R Z5270 u86 86),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z194,Z1789,Z4084,(R Z5826 u114 114)⟩,⟨(R u76 Z573 76),Z2151,Z4666,(R Z7097 u28 28)⟩,⟨(R u65 Z849 65),(R u104 Z2498 104),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z7733 u28 28)⟩,⟨Z1391,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5431,Z1391⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z1834,(R (R Z4162 u20 20) u84 84),(R Z6804 u116 116)⟩,⟨(R u76 Z597 76),Z2204,Z4956,(R Z7287 u47 47)⟩,⟨(R Z968 u84 84),(R Z2637 u179 179),(R (R Z5152 u20 20) u84 84),(R Z7813 u116 116)⟩,⟨(R Z1499 u125 125),Z3353,(R Z5497 u114 114),(R Z1499 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z1562 63),Z3375,Z5590⟩,⟨(R u71 Z321 71),(R u104 Z1855 104),(R (R Z4184 u20 20) u84 84),Z6859⟩,⟨Z621,Z2244,(R Z5015 u114 114),(R Z7297 u28 28)⟩,⟨Z1049,(R Z2665 u119 119),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R Z7831 u47 47) u119 119)⟩⟩,⟨⟨(R u1 Z36 1),(R (R (R Z1656 u88 88) u94 94) u128 128),Z3470,(R Z5672 u107 107)⟩,⟨(R u71 Z362 71),(R (R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54) u166 166),(R Z4356 u117 117),(R Z6922 u28 28)⟩,⟨(R Z700 u110 110),(R u76 Z2288 76),(R (R (R Z5058 u20 20) u84 84) u86 86),(R Z7491 u28 28)⟩,⟨(R u7 Z1145 7),(R u57 Z2945 57),(R Z5220 u86 86),(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1726,Z3756,(R Z5789 u107 107)⟩,⟨(R u26 Z446 26),Z2083,Z4564,Z7009⟩,⟨(R u76 Z795 76),(R (R Z2449 u79 79) u107 107),(R (R Z5095 u20 20) u84 84),(R Z7593 u28 28)⟩,⟨(R u121 Z1279 121),(R u63 (R u57 Z3030 57) 63),(R (R (R Z5281 u86 86) u107 107) u117 117),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1816 u107 107),Z4114,Z6727⟩,⟨(R u76 Z580 76),Z2164,(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z7170 u47 47) u116 116)⟩,⟨(R u26 Z873 26),(R u121 Z2547 121),(R (R Z5125 u20 20) u84 84),(R (R Z7751 u28 28) u47 47)⟩,⟨(R u76 Z1439 76),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),Z5471,(R u76 Z1439 76)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1581,Z3390,(R Z5618 u107 107)⟩,⟨(R u71 Z328 71),(R u38 Z1876 38),(R Z4224 u86 86),(R Z6866 u47 47)⟩,⟨(R Z647 u79 79),Z2250,(R (R Z5023 u107 107) u114 114),(R Z7333 u28 28)⟩,⟨(R (R Z1074 u86 86) u117 117),Z2680,(R (R (R Z5172 u20 20) u84 84) u114 114),(R (R Z1074 u86 86) u117 117)⟩⟩,⟨⟨(R u1 Z41 1),(R u1 Z1672 1),Z3517,(R Z5753 u107 107)⟩,⟨(R u1 Z389 1),(R u104 (R u71 Z2007 71) 104),Z4396,Z6937⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R Z7516 u88 88)⟩,⟨(R u71 Z1172 71),(R u121 Z2955 121),(R Z5239 u86 86),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1760 u102 102),Z3866,(R (R Z5796 u107 107) u114 114)⟩,⟨(R Z462 u12 12),(R u57 Z2093 57),(R Z4594 u107 107),Z7056⟩,⟨Z800,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R Z5100 u20 20) u84 84),(R Z7615 u47 47)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z3034 57),(R (R Z5292 u86 86) u114 114),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z247,Z1821,(R (R Z4132 u20 20) u84 84),Z6741⟩,⟨(R u76 Z586 76),(R (R Z2185 u110 110) u122 122),(R (R Z4919 u20 20) u84 84),(R Z7199 u47 47)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z5132 u20 20) u84 84) u114 114),(R (R (R Z7767 u28 28) u47 47) u119 119)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z3319,(R (R Z5477 u107 107) u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1603 u79 79) u127 127),Z3422,Z5627⟩,⟨Z334,(R (R Z1920 u102 102) u117 117),(R (R Z4240 u86 86) u117 117),Z6889⟩,⟨Z654,Z2259,(R Z5030 u114 114),(R Z7413 u28 28)⟩,⟨Z1088,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z5181 u20 20) u84 84) u114 114),Z1088⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1695 65),Z3548,Z5761⟩,⟨(R u65 Z418 65),(R u71 Z2018 71),(R Z4434 u107 107),Z6953⟩,⟨(R u7 Z716 7),Z2334,(R (R (R (R Z5069 u20 20) u84 84) u86 86) u117 117),(R Z7554 u47 47)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2962 121),(R (R Z5249 u86 86) u107 107),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R Z164 u20 20),Z1773,(R Z4056 u86 86),(R (R Z5805 u107 107) u114 114)⟩,⟨(R Z515 u12 12),(R u121 Z2128 121),(R Z4614 u107 107),(R Z7072 u28 28)⟩,⟨(R u65 Z843 65),(R (R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64) u176 176),(R (R Z5113 u20 20) u84 84),(R (R Z7633 u28 28) u88 88)⟩,⟨Z1379,Z3071,(R (R (R Z5299 u86 86) u114 114) u117 117),Z1379⟩⟩,⟨⟨(R Z295 u102 102),Z1828,(R (R Z4152 u20 20) u84 84),(R Z6761 u47 47)⟩,⟨(R u76 Z591 76),Z2191,(R Z4932 u86 86),(R Z7262 u47 47)⟩,⟨Z961,Z2620,(R (R Z5149 u20 20) u84 84),Z7799⟩,⟨(R (R Z1496 u94 94) u125 125),Z3328,(R Z5484 u117 117),(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3441,(R (R Z5639 u114 114) u117 117)⟩,⟨(R u7 Z339 7),(R u38 Z1931 38),(R Z4336 u107 107),Z6905⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z2282,(R (R Z5043 u114 114) u117 117),Z7454⟩,⟨(R u7 Z1135 7),(R Z2848 u56 56),(R Z5214 u86 86),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1704 65),Z3647,(R (R Z5775 u114 114) u117 117)⟩,⟨(R u65 Z427 65),(R u120 (R u104 Z2073 104) 120),(R Z4554 u107 107),(R Z6972 u28 28)⟩,⟨Z761,(R (R Z2344 u110 110) u125 125),(R (R Z5090 u20 20) u84 84),(R Z7588 u28 28)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u63 (R u57 Z3019 57) 63),(R (R Z5273 u86 86) u117 117),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1797,(R Z4086 u107 107),(R Z5841 u114 114)⟩,⟨(R u76 Z574 76),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z4904 u20 20) u84 84) u86 86),Z7154⟩,⟨(R u65 Z851 65),Z2507,(R (R Z5119 u20 20) u84 84),(R Z7734 u28 28)⟩,⟨Z1393,(R (R (R Z3118 u116 116) u122 122) u128 128),Z5436,Z1393⟩⟩,⟨⟨(R u7 Z304 7),Z1838,(R (R (R Z4167 u20 20) u84 84) u114 114),(R Z6808 u28 28)⟩,⟨(R u76 Z598 76),(R (R Z2210 u47 47) u171 171),(R Z4960 u114 114),(R Z7288 u116 116)⟩,⟨Z1023,(R (R Z2660 u116 116) u119 119),(R (R Z5155 u20 20) u84 84),(R (R Z7815 u47 47) u116 116)⟩,⟨Z1553,Z3355,(R Z5499 u117 117),Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12563 ok12563)
