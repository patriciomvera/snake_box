import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s37107 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 8560081975002093977638) (lf 90117)) (node (lf 368677) (lf 1035947770123173978) (lf 368677) (lf 368677)) (node (lf 57729259987013) (lf 136353133035596) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960171) (lf 972865490374623252) (lf 16040960171) (lf 16040960171))) (node (node (lf 95118293049477) (lf 3359103) (lf 1071975470382039088) (lf 95118293049477)) (node (lf 130304007577741) (lf 13690830872) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 1103473179177041956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 828750302432985110) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 1008892084880637963) (lf 1044953874765250640) (lf 47832447000599)) (node (lf 16644571321) (lf 8265006130714777223212) (lf 16644571321) (lf 16644571321)) (node (lf 16644776136) (lf 7453151215494289850380) (lf 16644776136) (lf 16644776136)) (node (lf 1153061708849987774) (lf 7453205266386399789082) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8117414157133615939732) (lf 1035930177937129530) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389089) (lf 17046683702) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961617) (lf 972874285930905612) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277089) (lf 7453340377673756033056) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3539287) (lf 7453376409769309945894) (lf 1204359)) (node (lf 1035923583015338118) (lf 17046757502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 14630469718) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941677) (lf 7674593213570546450452) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 102263641554968) (lf 936857586492899398) (lf 1433739)) (node (lf 7449468971) (lf 1144034160575987736) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 1103489671985922086) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 7305658333195195957270) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269787) (lf 1008900883591462956) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 126455380754476) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 8781325796003048243212) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 7453277323980437848090) (lf 3449251) (lf 3449251))) (node (node (lf 10805829783) (lf 13422362635) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 1144016568389894202) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1594330349826490402) (lf 8191237151226128269324) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3522861) (lf 1071975469308297248) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 8781695105466144456742) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1116978477548142616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 136354877866086) (lf 14698520779) (lf 14698520779)) (node (lf 7449976913) (lf 118759605043220) (lf 7449976913) (lf 7449976913))) (node (node (lf 3288604689) (lf 119852807421963) (lf 1071984267011932264) (lf 3288604689)) (node (lf 401455) (lf 837755298235498524) (lf 401455) (lf 401455)) (node (lf 101553310987325458780586000) (lf 1103509463866605616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854497302812229816) (lf 118759605059606) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6862900449933387776138) (lf 9328820278) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244511) (lf 981890277923356726) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451407) (lf 6125039685380314759180) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 972891879056736282) (lf 3162383) (lf 3162383))) (node (node (lf 87045020344130017658339344) (lf 1144026463994478603) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 12885590080) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 8781695091172493295628) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522875) (lf 972874287541518372) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3375481) (lf 118759605272624) (lf 598041)) (node (lf 59926403964965) (lf 126450682740760) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 134702523645972) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007667) (lf 8560181044298291658772) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 85765531074571) (lf 972886384317087812) (lf 1220629)) (node (lf 3959873587) (lf 10469687324) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103509466014089296) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 8560181045397803286550) (lf 1941693) (lf 1941693))) (node (node (lf 103914654638235) (lf 864793387331960843) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200551866527) (lf 688182) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915530023070) (lf 8191102043237306908684) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3490073) (lf 7305676353091263610912) (lf 3490073) (lf 3490073))) (node (node (lf 2886000675) (lf 119852807929867) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1144024264971305032) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 6272586620770541846548) (lf 8121032807) (lf 8121032807)) (node (lf 3162439) (lf 7674737337554715590692) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 909828290939273254) (lf 155659)) (node (lf 94569074278532) (lf 1144034160575987723) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 704596) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040681643) (lf 828752501322055700) (lf 16040681643) (lf 16040681643))) (node (node (lf 774704907278172292) (lf 3506559) (lf 909831590682116158) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 119852807913496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 1103490771363348516) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7453205264187376533526) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291973655) (lf 1116978478555529244) (lf 1044957173837004894) (lf 10256777044239291973655)) (node (lf 1531963) (lf 9371810775139363586092) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 8559955859918876213260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067233) (lf 828753601236353050) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302559) (lf 105562176667712) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 8265006138411358617658) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 882806691430170636) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 8560172043696106668064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3473755) (lf 8560181054193896308774) (lf 1335435)) (node (lf 3288653861) (lf 1144040758250029158) (lf 3288653861) (lf 3288653861)) (node (lf 1044949476249747652) (lf 15435874390) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927727) (lf 6494019607249497178132) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695879) (lf 105557411430411) (lf 1071965575314260038) (lf 1695879)) (node (lf 11879702699) (lf 15435874328) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 134704671277094) (lf 16040714443) (lf 16040714443)) (node (lf 141303956300009) (lf 8191102048734865047574) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85232590957989897477251082) (lf 11543863340) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 846779546229620890) (lf 900822184887795766) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 6493947545257412608012) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 909828290133966874) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 112159246417996) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8486484160886587736122) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 8560181039900245147660) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 7305658340891777351716) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 1044936280029069354) (lf 10000375941)) (node (lf 11745468587) (lf 94563771711512) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 1103463281961631756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 7453340371076686266388) (lf 7449747505) (lf 7449747505))) (node (node (lf 1812111379) (lf 123154631229464) (lf 8191237178713918963774) (lf 1812111379)) (node (lf 4362477613) (lf 8043645193033766928412) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 134704134553680) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007707) (lf 7305766419586253045782) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539877081226) (lf 119855827861558) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148511) (lf 1116998268757737526) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195727) (lf 7010483400919983849484) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 8781650062872800903194) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972785569808) (lf 119855827861588) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11953832472922519257092) (lf 9150566950839874437184) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288167) (lf 6124994653782087483412) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309887) (lf 882806693040783396) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3473785) (lf 972881984928333872) (lf 221195)) (node (lf 11068532857727317475340) (lf 12482723864) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849485) (lf 1103492969312894996) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 8781559987581718446100) (lf 2023669) (lf 2023669))) (node (node (lf 5704458261) (lf 900805696441352220) (lf 999917877686157380) (lf 5704458261)) (node (lf 3422855189) (lf 9150566931048665137180) (lf 3422855189) (lf 3422855189)) (node (lf 1531270608053633044) (lf 1103512766159634536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 8781559988681230073878) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230805) (lf 102263641767994) (lf 121506572230805) (lf 121506572230805)) (node (lf 9371810785588751483038) (lf 123151745466422) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 193520556818464) (lf 7010528436916257636364) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 972874287273082912) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 123154631229526) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854519879) (lf 136352864600136) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 8121032777) (lf 7231817312605183361044) (lf 8121032777) (lf 8121032777)) (node (lf 3342663) (lf 972891879727824932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 1044936279760633894) (lf 548899)) (node (lf 1368103) (lf 1117015860944044043) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023300) (lf 14630469716) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 130857723052202) (lf 972867689397911572) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 139275) (lf 85770966892568) (lf 1044939579503476798) (lf 139275)) (node (lf 8707709976289488437388) (lf 139646433132568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 1103509463061299236) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 828752501456273430) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134634630) (lf 864785690750451723) (lf 10134634630) (lf 10134634630)) (node (lf 11585104751532957843482) (lf 94563772039212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350219) (lf 828744804203675660) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248821441) (lf 828755800259641370) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 12886007872) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 109963645616186) (lf 106115288670369) (lf 106115288670369)) (node (lf 8302034753247350751392) (lf 999900281742016524) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195179) (lf 972888580924456992) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3244383) (lf 8560199068592405823526) (lf 1597603)) (node (lf 7046832167) (lf 837755296490422296) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7305703368091958116372) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837191354269830) (lf 112159514787864) (lf 999913478834339920) (lf 927837191354269830)) (node (lf 11745452199) (lf 774704903452196892) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1103492970789290026) (lf 1712209) (lf 1712209)) (node (lf 136905775456441) (lf 828759098526138390) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194837147) (lf 102258474139659) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 981886979388424246) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 7305604284502109274124) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 7674701303260138422298) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 112155958018059) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 126456320278586) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 8560199054298754662412) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408183) (lf 8191102056431446442020) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 7674755355251759988778) (lf 13221666949)) (node (lf 11745452195) (lf 102258474139672) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 909804098797781004) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385143260479536) (lf 7674728321559367811092) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12013707411) (lf 126452897726488) (lf 972888582937722942) (lf 12013707411)) (node (lf 105564995961004) (lf 85767679016988) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329751240) (lf 134705745166440) (lf 123159329751240) (lf 123159329751240)) (node (lf 2105589) (lf 7674728322658879438870) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 123151745204235) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 112155823800374) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 8781370831999322030092) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227925) (lf 7453223284083444187168) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454621) (lf 1106004) (lf 123708011454621) (lf 123708011454621)) (node (lf 918844288368394372) (lf 126456722931776) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 7010438369321756573716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 118759605174308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1269899) (lf 3219847) (lf 7674737344151785357360) (lf 1269899)) (node (lf 130304007577771) (lf 12885426200) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1103489670912180246) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 5903651740395191353366) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 85770967351324) (lf 972891882009526342) (lf 85771907383428)) (node (lf 20669825044) (lf 126454307012636) (lf 20669825044) (lf 20669825044)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358887647) (lf 8560289131788860375062) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103914654638229) (lf 102260353220619) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 1008926169741606966) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212121) (lf 8191120057635816423436) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391773) (lf 882806692772347936) (lf 3391773) (lf 3391773))) (node (node (lf 11476983971) (lf 126452897726550) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1144026463994544204) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 6125039689778361270292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 8560289139485441769508) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 7305793449980110340134) (lf 1204357)) (node (lf 6912663591) (lf 15436144742) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013063) (lf 16643981396) (lf 119311039013063) (lf 119311039013063)) (node (lf 893005) (lf 828753600833699860) (lf 893005) (lf 893005))) (node (node (lf 385035) (lf 94560952975371) (lf 936856486981271620) (lf 385035)) (node (lf 4228259887) (lf 126450683002904) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 8560027923010472411158) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910037) (lf 94563771711499) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 11543429164) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 7453160222693544607756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 7674611231267590848538) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 1144019866924613643) (lf 4228112407) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 112162668904506) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746396616225063072) (lf 7453340366678639755276) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375405) (lf 8560226086891635212320) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3408225) (lf 999917875672891430) (lf 172037)) (node (lf 860197) (lf 981870486713761816) (lf 860197) (lf 860197)) (node (lf 120410416455883) (lf 139652607492186) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 882806691967041556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957261) (lf 9060401176) (lf 127557845844072) (lf 5435957261)) (node (lf 16040452263) (lf 85767544553500) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1103489672657010736) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956054201) (lf 882806692101259286) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102815008776339) (lf 112159246352438) (lf 102815008776339) (lf 102815008776339)) (node (lf 864795044787617948) (lf 1116994970222805046) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690001999) (lf 8191048000041778364428) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 972888580521803802) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 1008918473160097803) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 9372062984415078187066) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 8781587004781436207116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 972870989006585892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3359091) (lf 882806693846089776) (lf 1630343)) (node (lf 1417261) (lf 5771804696) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 675621316220600340) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007735) (lf 7453376399873705295892) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 774704906874748956) (lf 999917877283504190) (lf 14161207443)) (node (lf 12886352044) (lf 1116978477548601372) (lf 12886352044) (lf 12886352044)) (node (lf 6107603027) (lf 1103512763743715396) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 7453376400973216923670) (lf 2007277) (lf 2007277))) (node (node (lf 1279038238836817932) (lf 126452897726518) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117051) (lf 1035940071326974006) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008928926708908190) (lf 6272640659568023879692) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 7305658338692754096160) (lf 3277079) (lf 3277079))) (node (node (lf 123158188531870) (lf 136347495596043) (lf 123158188531870) (lf 123158188531870)) (node (lf 112163609419908) (lf 9372062987713613070400) (lf 112163609419908) (lf 112163609419908)) (node (lf 9076843046387410583718) (lf 972859992816402452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 7453340379872779288612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 8560199074089963962416) (lf 42334217805837)) (node (lf 103915728511141) (lf 1008916274136809496) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 1103492969715548186) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 7453178242589612261398) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 85767678558219) (lf 1044953874094161990) (lf 85771907383428)) (node (lf 11437512784544503578646) (lf 981879282806997036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 828743704692031500) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310257855) (lf 828750302701420570) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 103914386137229) (lf 1008908580172857402) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 1035951066443415606) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490649) (lf 7231916387398939181068) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 118759605141536) (lf 3522845) (lf 3522845))) (node (node (lf 15235113123) (lf 1008926169741606923) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1035940071327055948) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093896) (lf 7010483405318030360596) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375437) (lf 828759099599880230) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 855785095410728998) (lf 155653)) (node (lf 303109) (lf 1117012563415990362) (lf 303109) (lf 303109)) (node (lf 4899528773) (lf 139651667968076) (lf 4899528773) (lf 4899528773)) (node (lf 15906463915) (lf 8560009907512451268628) (lf 15906463915) (lf 15906463915))) (node (node (lf 112710479093893) (lf 3383707) (lf 8781695110963702595632) (lf 112710479093893)) (node (lf 103915460010125) (lf 1035940071326973976) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1103478676735262756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 7010483406417541988374) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 10470088732) (lf 1071975472529522768) (lf 47832447049751)) (node (lf 2031801) (lf 105564659515436) (lf 2031801) (lf 2031801)) (node (lf 136354476007624) (lf 7674512144379207122956) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153061708313116862) (lf 7453223280784909303834) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8117414157133615939724) (lf 1144016568389681163) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744825) (lf 1144040757645852726) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961569) (lf 8191147079233580695564) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326241) (lf 7674701306558673305632) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 3359067) (lf 7674737338654227218470) (lf 1335431)) (node (lf 126455045701766) (lf 17046683659) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668906181) (lf 1117012562409111638) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906480301) (lf 972868788909555732) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 102258473893899) (lf 118760544862278) (lf 1695883)) (node (lf 4228243495) (lf 15033171992) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1103490771497566246) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 7453232285785140805654) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738724379) (lf 1008900880973791243) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221098) (lf 136350985551916) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253801626) (lf 6051225687487578062860) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 7674638252865355120666) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 13422911560) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 12482953274) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892579) (lf 7453376395475658784780) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 8781695102167609573408) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 909828291207708714) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1144000075715018776) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 139653412798566) (lf 13893198019) (lf 13893198019)) (node (lf 7449976881) (lf 999900282278887444) (lf 7449976881) (lf 7449976881))) (node (node (lf 5436088337) (lf 119856096296984) (lf 7305793463174249873470) (lf 5436088337)) (node (lf 4362477615) (lf 837755298369716252) (lf 4362477615) (lf 4362477615)) (node (lf 114912858317001) (lf 1103512762401538096) (lf 114912858317001) (lf 114912858317001)) (node (lf 9187586568371679461560) (lf 999900282413105174) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043492070650799079562) (lf 9060401206) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 1008911876090232886) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 6272613637970259607564) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 8191291202118238208026) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 9060401236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 42336097181763) (lf 12885606464) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407277777095) (lf 5682272796012252938260) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211583) (lf 8560081973902582349860) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1188989885655154692) (lf 3408249) (lf 1044936280431722544) (lf 1188989885655154692)) (node (lf 26941055082509) (lf 139646432886808) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 101165002874900) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 7674755343157132083220) (lf 811059) (lf 811059))) (node (node (lf 5704425491) (lf 837755296490422283) (lf 8560181070686570725444) (lf 5704425491)) (node (lf 12550824099) (lf 1144000075715493916) (lf 12550824099) (lf 12550824099)) (node (lf 119860928987282) (lf 134705745428584) (lf 119860928987282) (lf 119860928987282)) (node (lf 1810621) (lf 7674755344256643710998) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682651) (lf 918836587625283642) (lf 121506840682651) (lf 121506840682651)) (node (lf 864796144299262110) (lf 126450682986550) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 8560036924712169029644) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 7453250305681208459296) (lf 3162395) (lf 3162395))) (node (node (lf 3422871587) (lf 119856096297046) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 119860189937736) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047274569) (lf 6493947549655459119124) (lf 7047274569) (lf 7047274569)) (node (lf 3211591) (lf 972886382169604132) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 936849888703545382) (lf 286731)) (node (lf 11074289796) (lf 1144034161448697946) (lf 11074289796) (lf 11074289796)) (node (lf 5436416069) (lf 126450683002964) (lf 5436416069) (lf 5436416069)) (node (lf 15235375275) (lf 7010501419716539875348) (lf 15235375275) (lf 15235375275))) (node (node (lf 918820095354028164) (lf 3539327) (lf 936853188446388286) (lf 918820095354028164)) (node (lf 8707655931444491223180) (lf 688152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 1103492970386636836) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 972865490508840982) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044239291965458) (lf 1144000075715018763) (lf 1071984269159415912) (lf 10256777044239291965458)) (node (lf 34638576050203) (lf 109962706092076) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 8781316788803793485836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249067201) (lf 7453232287984164061210) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214846491) (lf 105558888153099) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 105565599039546) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441441) (lf 891813890684928012) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 972886381901168672) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3490139) (lf 7674755353052736733222) (lf 1597579)) (node (lf 319525) (lf 1144050653854679160) (lf 319525) (lf 319525)) (node (lf 1044953874296258756) (lf 16643981398) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438291535) (lf 7453250299084138692628) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433759) (lf 109960223064088) (lf 936859785516154954) (lf 1433759)) (node (lf 11879702695) (lf 16643981336) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1103503965637296166) (lf 14966972615) (lf 14966972615)) (node (lf 141303956299993) (lf 8560036930209727168534) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85232590957989897410068490) (lf 1116987273641295883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 918836583665713206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853149) (lf 828747003226963980) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 936849887898239002) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 112155823800331) (lf 14966579355) (lf 14966579355)) (node (lf 6644342851) (lf 9150566947541339553850) (lf 6644342851) (lf 6644342851)) (node (lf 1892455) (lf 8781541968785162420236) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 7453232293481722200100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 7453340383171314171946) (lf 11074117765)) (node (lf 102815948431523) (lf 981879282806915096) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1103473177566429196) (lf 1679437) (lf 1679437)) (node (lf 7315726417) (lf 972881983049285652) (lf 7315726417) (lf 7315726417))) (node (node (lf 1812127763) (lf 1105944) (lf 7674737351848366751806) (lf 1812127763)) (node (lf 532529) (lf 105563585773596) (lf 532529) (lf 532529)) (node (lf 1008921229322191048) (lf 16443441336) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007675) (lf 7453340372176197894166) (lf 1007675) (lf 1007675))) (node (node (lf 1286173) (lf 119852807667723) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 1144019866924613686) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 7231844329804901122060) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 6125057710773940551712) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910173) (lf 119852807913483) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342723) (lf 123158187999296) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608413863) (lf 6272568606372032331796) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 891813892295540772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3506553) (lf 7305793455477668479024) (lf 352267)) (node (lf 11068532859376786243596) (lf 1144016568389681176) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886871693) (lf 1103473178237517846) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 972891878654083092) (lf 2007267) (lf 2007267))) (node (node (lf 5704491029) (lf 900805696709787676) (lf 1044953873959944260) (lf 5704491029)) (node (lf 20669939748) (lf 9371927859933582409756) (lf 20669939748) (lf 20669939748)) (node (lf 186922681532436) (lf 5534689831825006821388) (lf 186922681532436) (lf 186922681532436)) (node (lf 14093884496544902529118) (lf 972891878788300822) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 103914386186381) (lf 102260219002891) (lf 103914386186381) (lf 103914386186381)) (node (lf 1144019871287591070) (lf 704566) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457250336) (lf 7305676342096147333132) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293467) (lf 8560081971703559094304) (lf 3293467) (lf 3293467))) (node (node (lf 11476967587) (lf 1106006) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511682) (lf 139651399532616) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 991337) (lf 7305604288900155785236) (lf 991337) (lf 991337)) (node (lf 3408201) (lf 8560226089090658467876) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 9518817198302440800260) (lf 3424597) (lf 1071957877524906022) (lf 9518817198302440800260)) (node (lf 3691307043) (lf 1144037459715145824) (lf 3691307043) (lf 3691307043)) (node (lf 114912455614661) (lf 1117012562409111636) (lf 114912455614661) (lf 114912455614661)) (node (lf 129757540335786) (lf 8191093040436098662420) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 253969) (lf 85763786211339) (lf 1071961177267748926) (lf 253969)) (node (lf 1433647) (lf 119852807929880) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1044925281758674980) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7231862349700968775702) (lf 7986798647) (lf 7986798647))) (node (node (lf 10604437638) (lf 918828887084204043) (lf 10604437638) (lf 10604437638)) (node (lf 11585104749883086422042) (lf 981879282807242796) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 7010438364923710062604) (lf 122610379350171) (lf 122610379350171)) (node (lf 1157564758855778496) (lf 7010528444612839030810) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 2080595991) (lf 12885426187) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 9371846811632964010042) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191840) (lf 1044936278015803404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244331) (lf 8191264183819008819232) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 972891879862042662) (lf 7158066364012550996100)) (node (lf 860199) (lf 864776894657298456) (lf 860199) (lf 860199)) (node (lf 99739700883462732043010058) (lf 9150593986731289870426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 972874286467776532) (lf 16040911023) (lf 16040911023))) (node (node (lf 139277) (lf 9060384792) (lf 1044949475108126800) (lf 139277)) (node (lf 12819226795) (lf 8043555121041219354652) (lf 12819226795) (lf 12819226795)) (node (lf 44535523156041) (lf 909820591472197674) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775325369) (lf 972874286601994262) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102814874558611) (lf 102263909990454) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 1008908577555300406) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 7453178237092054122508) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7453376403172240179226) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104918) (lf 112159514869836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 8781559983183671934988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 972888581595545642) (lf 13221798021)) (node (lf 12550791339) (lf 105557411676184) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162629) (lf 1103512759985618956) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657385143260282928) (lf 972885281584218132) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14161191059) (lf 136348502523928) (lf 8191264200311683235902) (lf 14161191059)) (node (lf 11879694508) (lf 981870486714220572) (lf 11879694508) (lf 11879694508)) (node (lf 123159329734856) (lf 134706147819630) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105581) (lf 972885281718435862) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 1105974) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 112155958018102) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612367) (lf 7305649320498383061004) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 972867690203217952) (lf 3162391) (lf 3162391))) (node (node (lf 105563922088092) (lf 688139) (lf 105563922088092) (lf 105563922088092)) (node (lf 918844288368394372) (lf 136352327729216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 7231799298206673846292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473729) (lf 999900283352629284) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1400971) (lf 3375485) (lf 972886382974910512) (lf 1400971)) (node (lf 103915460059301) (lf 1035933474257109016) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 1103490770423824406) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 6125012669280108625942) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 85767544340491) (lf 8560226107782356140102) (lf 85771907383428)) (node (lf 30239992635415) (lf 136349911810076) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672326) (lf 6124985642184786214924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358887615) (lf 6051252716781923729434) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506840682645) (lf 102263910219834) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926223028272) (lf 14630469686) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 8560054939110678544396) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440925) (lf 891813892027105312) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 136348502523990) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 981896874993303628) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080093896) (lf 6272613642368306118676) (lf 136355080093896) (lf 136355080093896)) (node (lf 3244363) (lf 8781695104366632828964) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 7453367402570055188518) (lf 1335429)) (node (lf 10847144912193109418018) (lf 15435874315) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107132035271) (lf 17046683732) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 7010510426915794632724) (lf 892973) (lf 892973))) (node (node (lf 647215) (lf 94567328481304) (lf 118760410644548) (lf 647215)) (node (lf 7449485359) (lf 139646433148952) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 6494001593950499291158) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 94567328825388) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 1035922479141011500) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 7674521151578461880332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 972870988335497242) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 918844284475113544) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 8486421110491804434490) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 7674701295563557027852) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 8781587015776552484896) (lf 3391789) (lf 3391789)))) (node (node (node (lf 303109) (lf 3440993) (lf 1044953871946678310) (lf 303109)) (node (lf 860209) (lf 1008892084880637976) (lf 860209) (lf 860209)) (node (lf 13893214411) (lf 126458870415456) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452463) (lf 891813891221798932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 270353) (lf 5771558923) (lf 130856380727406) (lf 270353)) (node (lf 16040583343) (lf 85767678771228) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 1103490772168654896) (lf 5436448841) (lf 5436448841)) (node (lf 136904835801273) (lf 891813891356016662) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194820755) (lf 112155286749195) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 1144016568389681206) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 8559982881516640485388) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 8191264180520473935898) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 1008918476045942860) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 109964048269376) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 1071975467966119948) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440955) (lf 828759099465662500) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204805) (lf 3391859) (lf 891813893100847152) (lf 204805)) (node (lf 26941055131685) (lf 119852807667736) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 1103469879568367636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974931) (lf 7674737328758622568468) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 774704900767711243) (lf 1044953873557291070) (lf 12013756563)) (node (lf 1466419) (lf 1144000075715477532) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 1103496271203270726) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 7674737329858134196246) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305586188) (lf 136348502523958) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117039) (lf 1144026463994478646) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479582) (lf 828753600296828940) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293463) (lf 7453232291282698944544) (lf 3293463) (lf 3293463))) (node (node (lf 123158188531868) (lf 139647037456468) (lf 123158188531868) (lf 123158188531868)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8559964871516177481748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 972881984123027492) (lf 3178821) (lf 3178821)))) (node (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 972891880533131312) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 13422362648) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 909811795379175450) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 7674539171474529533974) (lf 1728691) (lf 1728691))) (node (node (lf 10470203524) (lf 981870489734168604) (lf 8560289158177139441734) (lf 10470203524)) (node (lf 11437512780695877238806) (lf 11543167020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007624) (lf 7010429357724455305228) (lf 136354476007624) (lf 136354476007624)) (node (lf 140203773386943) (lf 7010483408616565243930) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506572181645) (lf 12483354682) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421873) (lf 1144037459110920246) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025179297) (lf 7305703363693911605260) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 999900283084193824) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 1008926172627337306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 119860458373196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644907208) (lf 7231844334202947633172) (lf 16644907208) (lf 16644907208)) (node (lf 3391821) (lf 7305703377987562766374) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 882806693175001126) (lf 286725)) (node (lf 94569074278532) (lf 1117012562409111563) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416071) (lf 119852807929940) (lf 5436416071) (lf 5436416071)) (node (lf 16040878283) (lf 6125057704176870785044) (lf 16040878283) (lf 16040878283))) (node (node (lf 112711552835717) (lf 3408255) (lf 882809992917844030) (lf 112711552835717)) (node (lf 130303739076749) (lf 1144026463994478616) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 134702523777060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 7231844335302459260950) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923090) (lf 10469212171) (lf 8781650092559614853200) (lf 10256632915856673923090)) (node (lf 16644571321) (lf 8486367059599694495788) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 972858892767887372) (lf 1794139) (lf 1794139)) (node (lf 1148553160883421374) (lf 972867689800564762) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8117414155484147122316) (lf 918839882200645643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 1144050653250650166) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 8560081960708442816524) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 7305793446681575456800) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3391835) (lf 972886382303821862) (lf 1597575)) (node (lf 126455515504774) (lf 17046790270) (lf 126455515504774) (lf 126455515504774)) (node (lf 128107668971721) (lf 15033172054) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 8191102047635353419796) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 102263909990424) (lf 999907981276201030) (lf 1302663)) (node (lf 7449468967) (lf 1035951066443415576) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 1103492970520854566) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 7674593214670058078230) (lf 25233924214) (lf 25233924214))) (node (node (lf 85231410240267290920763402) (lf 11543830572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 139649520484396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 990912328639266970) (lf 6125012663782550487052) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 8191147086930162090010) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 1117002667811340360) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1144016568389910586) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 7674737324360576057356) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 6494001601647080685604) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 936849888971980842) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 864785690750451736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 139654620758136) (lf 14698537163) (lf 14698537163)) (node (lf 7449944145) (lf 1044936278552674324) (lf 7449944145) (lf 7449944145))) (node (node (lf 1204243) (lf 123154362794008) (lf 7453367415764194721854) (lf 1204243)) (node (lf 4362477613) (lf 102265050841116) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 134703329247300) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854496202495295672) (lf 1044936278686892054) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618172539944263818) (lf 5771804683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956087) (lf 12885426230) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 6493974566855176880140) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 8560226083593100328986) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919820304) (lf 5772050443) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 8265123235300205346880) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 5903633724897170210836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244351) (lf 8781442902787499622436) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 3424633) (lf 1071957878195994672) (lf 1138699)) (node (lf 11068262641749675245580) (lf 864793387331960856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871749) (lf 1103489670777962516) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 972888580119150612) (lf 679987) (lf 679987))) (node (node (lf 1946361877) (lf 837755301926486044) (lf 972891881875308612) (lf 1946361877)) (node (lf 12550824083) (lf 8265123215508996046876) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647172) (lf 127557845344360) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153055660864929980) (lf 972888580253368342) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 86322065875085) (lf 918836583665713163) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287689390) (lf 139646433132598) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332689952801) (lf 8781397853597086302220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 7305703374689027883040) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 123154362794070) (lf 6644097059) (lf 6644097059)) (node (lf 12027664488512367419458) (lf 123158724870216) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 860263) (lf 828747003763834900) (lf 860263) (lf 860263)) (node (lf 3227975) (lf 8560181053094384680996) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 118759605190694) (lf 286739)) (node (lf 94569074278532) (lf 15033491552) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028805) (lf 139646433149012) (lf 7047028805) (lf 7047028805)) (node (lf 130857723248842) (lf 7453223277486374420500) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 918828891447050372) (lf 85770966892555) (lf 118760007991358) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 126450682986520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 1103496268921569316) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 8191075027137100775446) (lf 8523800663) (lf 8523800663))) (node (node (lf 86871553228934) (lf 94561624227851) (lf 8781695136252470034526) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 8265060173910305767468) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844702937114) (lf 5682272791614206427148) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249018081) (lf 8191102050933888303130) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846487) (lf 981890277923356683) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 8486367067296275890234) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 909828289194442764) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457321) (lf 8560181050895361425440) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3539291) (lf 972888581327110182) (lf 1335443)) (node (lf 7046750245) (lf 774704900767711256) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874766045382) (lf 17046683734) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13503584176538181550126) (lf 828759098391920660) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 112159246352408) (lf 999910180299456586) (lf 1695903)) (node (lf 12819243183) (lf 17046683672) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1103509463195516966) (lf 16040714439) (lf 16040714439)) (node (lf 141303956299961) (lf 7305676347593705472022) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87421711769747) (lf 1144008871808172043) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559227) (lf 102260219002934) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 7010456379322219577356) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 999900282681540634) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 112159514853452) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 123157785346106) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482311) (lf 7674755338759085572108) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522869) (lf 7674593222366639472676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 8191210146121038413866) (lf 13221601413)) (node (lf 11611234467) (lf 11543085080) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 1103478675124649996) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047094321) (lf 7305793440084505690132) (lf 7047094321) (lf 7047094321))) (node (node (lf 10134659219) (lf 196619) (lf 972886383914434622) (lf 10134659219)) (node (lf 106114751783085) (lf 109961632350236) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912791199944) (lf 14497022075) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007725) (lf 8191210135125922136086) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236565) (lf 119856096297014) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 13422362678) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 7305631306099873546252) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 828752502127362080) (lf 3178773) (lf 3178773))) (node (node (lf 123705863954589) (lf 119856096297044) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342661) (lf 8486511185782886891584) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 6493929535256949604372) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 909828290805055524) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614411) (lf 3539321) (lf 972885283463266352) (lf 614411)) (node (lf 97318390292645) (lf 105558753935384) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 747680009770287126) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 999917874464931860) (lf 2007251) (lf 2007251))) (node (node (lf 5704425477) (lf 918820094950866972) (lf 8191264204709729747014) (lf 5704425477)) (node (lf 20669939732) (lf 123155772080156) (lf 20669939732) (lf 20669939732)) (node (lf 52232641470535) (lf 5682263784414951669772) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902529086) (lf 8560226081394077073430) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121506572230797) (lf 102263910203450) (lf 121506572230797) (lf 121506572230797)) (node (lf 1144019321196232862) (lf 136347495612470) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457250336) (lf 7453250294686092181516) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326235) (lf 8781442900588476366880) (lf 3326235) (lf 3326235))) (node (node (lf 12013838499) (lf 704523) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 13690896460) (lf 113812943986883) (lf 113812943986883)) (node (lf 860233) (lf 7453178241490100633620) (lf 860233) (lf 860233)) (node (lf 3457353) (lf 999917875538673700) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 7453340380972290916390) (lf 1106053)) (node (lf 6912532515) (lf 1144037459110920203) (lf 6912532515) (lf 6912532515)) (node (lf 119310502125765) (lf 15033172052) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857051963562) (lf 8560027921910960783380) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 385041) (lf 85771235328024) (lf 891820490707484740) (lf 385041)) (node (lf 3288719403) (lf 123151745466392) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1103512761596231716) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7453223278585886048278) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871553228934) (lf 94563637493771) (lf 86871553228934) (lf 86871553228934)) (node (lf 94905178124557991190806554) (lf 11543412780) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 7231799293808627335180) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7305676349792728727578) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 1116998269764829248) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695649) (lf 918836584202731578) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005126304) (lf 1071957875780075532) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260715) (lf 8781559994178788212768) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3318163) (lf 8560226090190170095654) (lf 1089541)) (node (lf 401445) (lf 85767544340504) (lf 401445) (lf 401445)) (node (lf 12175202411205714526218) (lf 126458467762266) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718415) (lf 8560081965106489327636) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 5637341195) (lf 1071971072872398928) (lf 2214731789)) (node (lf 16040452267) (lf 94568469331996) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 134702523875376) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956185305) (lf 8560081966206000955414) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120407060603027) (lf 105557411676171) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 12482723894) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034775) (lf 7674539165976971395084) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 7674737332057157451802) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 981896874993221643) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 139650460008506) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 972891878117212172) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522871) (lf 8781397866791225835556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3482023) (lf 8560199070791429079082) (lf 1237127)) (node (lf 12550758563) (lf 112155286749208) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1071933685383413772) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385142991847472) (lf 8191237155624174780436) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10403111059) (lf 136347495104523) (lf 8781560010671462629438) (lf 10403111059)) (node (lf 105564995961004) (lf 10469670940) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 1103492972131467326) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 8191237156723686408214) (lf 2105565) (lf 2105565))) (node (node (lf 10477894764999764770828) (lf 442379) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691405487) (lf 1008918473160097846) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612319) (lf 7453223273088327909388) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 8560027928508030550048) (lf 3211543) (lf 3211543))) (node (node (lf 123156108132508) (lf 126452897726548) (lf 123156108132508) (lf 123156108132508)) (node (lf 109964384813188) (lf 139650862661696) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870068535266394278) (lf 7305586274501646270484) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506497) (lf 1044936279626416164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1663115) (lf 3391869) (lf 8560181059691454447664) (lf 1663115)) (node (lf 95119232770189) (lf 1144019866924613656) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1103492969447112726) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 7231817313704694988822) (lf 2023603) (lf 2023603))) (node (node (lf 10470203538) (lf 85771235786780) (lf 8781587036667273412678) (lf 10470203538)) (node (lf 34638307581975) (lf 139648446742556) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 6272559594774731063308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310388959) (lf 6125039693076896153626) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914654638221) (lf 981886982408585274) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 1117012562409111606) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212065) (lf 8781415867995595816972) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473693) (lf 909828290536620064) (lf 3473693) (lf 3473693))) (node (node (lf 15235080355) (lf 139647037456470) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1008918473160179788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16644907238) (lf 6493974571253223391252) (lf 16644907238) (lf 16644907238)) (node (lf 3293515) (lf 828755801064947750) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 972885282792177702) (lf 1597573)) (node (lf 127005338427555) (lf 16643981323) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107668906183) (lf 1144040757645852756) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315497005) (lf 7305658332095684329492) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105864873607178) (lf 9060139032) (lf 999906881764573252) (lf 9961593105864873607178)) (node (lf 3154468903) (lf 1008926169741606936) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 101166210834470) (lf 14027448523) (lf 14027448523)) (node (lf 139654621749478) (lf 828753600967917590) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 2214797333) (lf 981879282806915083) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 119858310889516) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 8191029985643268849676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 8191120065332397817882) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 109960223162440) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 102260353433658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024067) (lf 8191210129628363997196) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 999917875270238240) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3490145) (lf 8560289140584953397286) (lf 565253)) (node (lf 1333122667527847972) (lf 10469212184) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410282221763) (lf 136354475212896) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144045712428351662) (lf 909828289731313684) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 401425) (lf 9328836632) (lf 1044957171689521246) (lf 401425)) (node (lf 1450033) (lf 981870486713974812) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 1103496269726875696) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360920) (lf 909828289865531414) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073901723) (lf 9060384822) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 900825483422728246) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 8781343810401557757964) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293453) (lf 8560199061995336056858) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 13690830859) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 9371846814931498893376) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 8560289126291302236172) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473723) (lf 7231916400593078714404) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 3424627) (lf 909828291610361904) (lf 204817)) (node (lf 26941055131661) (lf 123151745204248) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 720657312494387220) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974899) (lf 972886381095862292) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 774704907143184412) (lf 7453376426261984362564) (lf 14161240211)) (node (lf 450611) (lf 981870486714236956) (lf 450611) (lf 450611)) (node (lf 6107619411) (lf 1103509465343000646) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 972886381230080022) (lf 2007229) (lf 2007229))) (node (node (lf 88521223397525) (lf 139647037456438) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117023) (lf 5772050486) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 7305658327697637818380) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326231) (lf 972868789714862112) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 139646433132555) (lf 1335331) (lf 1335331)) (node (lf 43435608825923) (lf 13422461000) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870067985174806694) (lf 6051225691885624573972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 972885282657959972) (lf 3195205) (lf 3195205)))) (node (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 999917876343980080) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 981896874993221656) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1103473178908606496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019663920054450) (lf 8191048005539336503318) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 981870486713761803) (lf 8781650087062056714310) (lf 1237015)) (node (lf 1573049) (lf 102266124582956) (lf 1573049) (lf 1573049)) (node (lf 15034163400) (lf 7231790286609372577804) (lf 15034163400) (lf 15034163400)) (node (lf 1153061708850118878) (lf 7231844337501482516506) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6936696433977169445004) (lf 12482723851) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421857) (lf 15435874358) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490641) (lf 7453277316283856453644) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 1044936279357980704) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 14630469643) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 16040960227) (lf 7305631310497920057364) (lf 16040960227) (lf 16040960227)) (node (lf 3440973) (lf 7453277330577507614758) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 891813892429758502) (lf 548869)) (node (lf 11544076450) (lf 1144034161180262490) (lf 11544076450) (lf 11544076450)) (node (lf 7047028807) (lf 123151745466452) (lf 7047028807) (lf 7047028807)) (node (lf 16040878251) (lf 6493992585651732906004) (lf 16040878251) (lf 16040878251))) (node (node (lf 112711552966797) (lf 3441023) (lf 891817192172601406) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 5772050456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 101166076616740) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7305631311597431685142) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044749778962) (lf 10470121500) (lf 8781695128555888640080) (lf 10256777031044749778962)) (node (lf 16644571321) (lf 9150449846254446313516) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067257) (lf 6272640667264605274138) (lf 17249067257) (lf 17249067257))) (node (node (lf 8117414157133615890572) (lf 105558753935371) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744817) (lf 7379562422871689527354) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 8781442889593360089100) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 972885282389524512) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3440987) (lf 8191246172719034187814) (lf 1204363)) (node (lf 1035923583015338118) (lf 1117019160485757030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211819716) (lf 1144037459110920278) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523735143) (lf 8560036929110215540756) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433735) (lf 105562176487448) (lf 1044943977549987910) (lf 1433735)) (node (lf 7449600047) (lf 1144037459110920216) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1103496269055787046) (lf 14966972619) (lf 14966972619)) (node (lf 25233924200) (lf 972868789043773462) (lf 25233924200) (lf 25233924200))) (node (node (lf 85232590831888008332066826) (lf 11543085067) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 864793387331960886) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305051) (lf 6272586616372495335436) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 891813891624452122) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 1144024265575612488) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 8191246158425383026700) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 999900283755282474) (lf 4630683653)) (node (lf 102816082665643) (lf 94563637493784) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698504387) (lf 16443179131) (lf 14698504387) (lf 14698504387)) (node (lf 7449944113) (lf 1071957876316946452) (lf 7449944113) (lf 7449944113))) (node (node (lf 1543675923) (lf 123151744958475) (lf 972885284402790462) (lf 1543675923)) (node (lf 401453) (lf 864776895999770652) (lf 401453) (lf 401453)) (node (lf 123709085573321) (lf 134703463465030) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040507) (lf 1071957876451164182) (lf 1040507) (lf 1040507))) (node (node (lf 8043618171440365453450) (lf 9328836662) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 1035933474257109046) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424664121374) (lf 828750301761896460) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 8781587012478017601562) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919787536) (lf 9328836692) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 119859653066816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 6051207677487115059220) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277119) (lf 855785095276511268) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3449251) (lf 7453340386469849055280) (lf 106507)) (node (lf 11068532859376786292748) (lf 102260219002904) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 1103490770289606676) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651140118577370775602) (lf 8191264177221939052564) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 46731190542357) (lf 864776894657298443) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 102266595197074) (lf 119857237147676) (lf 102266595197074) (lf 102266595197074)) (node (lf 186922681647124) (lf 134706148081774) (lf 186922681647124) (lf 186922681647124)) (node (lf 2089087) (lf 8191264178321450680342) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 918836587893719098) (lf 103914386186389) (lf 103914386186389)) (node (lf 1144019871287689374) (lf 119852807929910) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 193520556818512) (lf 6494019602851450667020) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244315) (lf 7674638256163890004000) (lf 3244315) (lf 3244315))) (node (node (lf 3422904355) (lf 123151745466379) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106405347394) (lf 126457259802696) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 8121032807) (lf 7010456383720266088468) (lf 8121032807) (lf 8121032807)) (node (lf 3260743) (lf 7674755351953225105444) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 999900283486847014) (lf 548883)) (node (lf 11544076420) (lf 15033171979) (lf 11544076420) (lf 11544076420)) (node (lf 7047094345) (lf 1008926169741606996) (lf 7047094345) (lf 7047094345)) (node (lf 130857723248810) (lf 7674584206371291693076) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 918828892453707914) (lf 102263641554955) (lf 999903583229689918) (lf 918828892453707914)) (node (lf 8707709974640019669132) (lf 136347495596056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 134704671260708) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 8560009908611962896406) (lf 8523800631) (lf 8523800631))) (node (node (lf 86871553228934) (lf 837764092583575563) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957909018) (lf 112161729380396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696388194831515674) (lf 6272568601973985820684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249018049) (lf 6494019610548032061466) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228128799) (lf 1008911876090232843) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 9150449853951027707962) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005191888) (lf 936849886958714892) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162411) (lf 7674755349754201849888) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3162463) (lf 8191264187117543702566) (lf 1597587)) (node (lf 401447) (lf 85765531074584) (lf 401447) (lf 401447)) (node (lf 1044953874766045380) (lf 1144040757645852758) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 17114718439) (lf 7010555462912068419604) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 112155286503435) (lf 118761215950928) (lf 1695919)) (node (lf 16040468655) (lf 1144040757645852696) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1103512761730449446) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456473) (lf 7453250300183650320406) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008792731) (lf 102263641554998) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 102260353220662) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 7231817308207136849932) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 7453340374375221149722) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 112159246434380) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9371954898024021098554) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 8191264172823892541452) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359031) (lf 972868789983297572) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 7674737340853250474026) (lf 11074183301)) (node (lf 12550774955) (lf 1144008871808172056) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 134702523580428) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385143260479568) (lf 7453367392674450538516) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10403094675) (lf 1138712) (lf 7674755366246876266558) (lf 10403094675)) (node (lf 105564995961004) (lf 112160655638556) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329751244) (lf 122058139721822) (lf 123159329751244) (lf 123159329751244)) (node (lf 25502367852) (lf 7305793441184017317910) (lf 25502367852) (lf 25502367852))) (node (node (lf 18143888236557) (lf 123154362794038) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608856825886) (lf 1144024264971190326) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862863) (lf 7453205258689818394636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 7305649331493499338784) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454623) (lf 123154362794068) (lf 123708011454623) (lf 123708011454623)) (node (lf 112163609419970) (lf 9371954901322555981888) (lf 112163609419970) (lf 112163609419970)) (node (lf 135805726941383) (lf 828744804740546580) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408193) (lf 936849888569327652) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155211) (lf 3187075) (lf 8191237171017337569328) (lf 1155211)) (node (lf 97318390292621) (lf 1008911876090232856) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 134702523662358) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 8560289130689348747284) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 918820090991050763) (lf 8781560015069509140550) (lf 83418980732527781374738436)) (node (lf 169328146415636) (lf 9371954881531346681884) (lf 169328146415636) (lf 169328146415636)) (node (lf 47834326425623) (lf 5903624713299868942348) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902398014) (lf 999917874599149590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521223348365) (lf 102263641784378) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 139646433148982) (lf 1581121) (lf 1581121)) (node (lf 193520556703776) (lf 7674611223571009454092) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375389) (lf 855785095008075808) (lf 3375389) (lf 3375389))) (node (node (lf 15235063971) (lf 1138774) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 1035940071327039564) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032777) (lf 6051252713483388846100) (lf 8121032777) (lf 8121032777)) (node (lf 3162443) (lf 1071975469576732708) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 972881984257245222) (lf 1138821)) (node (lf 3691372583) (lf 1144037459983581280) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147973) (lf 15435874388) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 6494001592850987663380) (lf 1941613) (lf 1941613))) (node (node (lf 253963) (lf 94567060045848) (lf 909834889216999492) (lf 253963)) (node (lf 3288719399) (lf 704536) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1103475378334548006) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 972867689532129302) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768341) (lf 94567328809004) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559963) (lf 981879282807259180) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 7305586270103599759372) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 7453250302382673575962) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 1144019867529101376) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 918836584336949306) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397715736690848) (lf 7305766414088694906892) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309867) (lf 972891879459389472) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106501) (lf 3375457) (lf 8781587019075087368230) (lf 106501)) (node (lf 7046832165) (lf 85767678558232) (lf 7046832165) (lf 7046832165)) (node (lf 12175256455500754599946) (lf 136354072559706) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718383) (lf 855785094202769428) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 9328820248) (lf 122060287705182) (lf 3288473613)) (node (lf 12819226791) (lf 837755296490635292) (lf 12819226791) (lf 12819226791)) (node (lf 6510223439) (lf 101166881923120) (lf 6510223439) (lf 6510223439)) (node (lf 141303956185273) (lf 855785094336987158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073885339) (lf 109960223064118) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 1035930175722176566) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 972862191302819852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7674755346455666966554) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 981896878281670732) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 9371981919621785370682) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 8191291194421656813580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 7453250307880231714852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3506545) (lf 855785096081817648) (lf 1368199)) (node (lf 6862972516324592599178) (lf 5637586968) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 1103464382010146836) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657384043480219696) (lf 8560172037099036901396) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12013723795) (lf 139647037456408) (lf 972891881472655422) (lf 12013723795)) (node (lf 12886352046) (lf 1035913683047972892) (lf 12886352046) (lf 12886352046)) (node (lf 5839167571) (lf 134704671522884) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 8560172038198548529174) (lf 2105533) (lf 2105533))) (node (node (lf 1279039888305635340) (lf 1138742) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 13690830902) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621479630) (lf 972867688861040652) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453079196) (lf 136348502523988) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112163408068740) (lf 9371981922920320254016) (lf 112163408068740) (lf 112163408068740)) (node (lf 8781695141208057757862) (lf 7453160227091591118868) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522881) (lf 1071957877390688292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 3416479) (lf 972888581998198832) (lf 1155085)) (node (lf 130303739125901) (lf 918844280247222296) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 765696607303057434) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7305604289999667413014) (lf 1859795) (lf 1859795))) (node (node (lf 10000416900) (lf 85770967367708) (lf 999917877820375110) (lf 10000416900)) (node (lf 11437512784544503578662) (lf 837764092583657516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419007622332438) (lf 6493920523659648335884) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310388927) (lf 6272613645666841002010) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506840682637) (lf 981886979388424203) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926222913568) (lf 15033172022) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 828759097855049740) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 936849888300892192) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 139646433148939) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 13690912844) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638249672) (lf 828750302298767380) (lf 15638249672) (lf 15638249672)) (node (lf 3342667) (lf 7453250308979743342630) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 8191237165519779430438) (lf 1138823)) (node (lf 95668720124038) (lf 16644137080) (lf 95668720124038) (lf 95668720124038)) (node (lf 119311039013061) (lf 1008926169741606998) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941709) (lf 7453232284685629177876) (lf 1941709) (lf 1941709))) (node (node (lf 1302667) (lf 9328574488) (lf 1071964475802632260) (lf 1302667)) (node (lf 4228243499) (lf 14630469656) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1103486373450989606) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 7231871356900223533078) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527685140) (lf 981879286095626284) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911211163) (lf 123156845821996) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 8559964867118130970636) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 8781415875692177211418) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 109960223178824) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 12482936890) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024035) (lf 7305793435686459179020) (lf 6913024035) (lf 6913024035)) (node (lf 3506477) (lf 1044953871544025120) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8781650069469870669862) (lf 1409392645)) (node (lf 1400875) (lf 1035913683047514136) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 139653010145376) (lf 13758980291) (lf 13758980291)) (node (lf 7449976937) (lf 936849887495585812) (lf 7449976937) (lf 7449976937))) (node (node (lf 663569) (lf 119855827861528) (lf 1071978769453793374) (lf 663569)) (node (lf 4362477615) (lf 10469425180) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 134704671359024) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812360888) (lf 936849887629803542) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073868947) (lf 5637586955) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 918839882200645686) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 6051252709085342334988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 8781559990880253329434) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293649) (lf 1117004866834595916) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 112163071557696) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 8781650055176219508748) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506491) (lf 7305703376888051138596) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 3252619) (lf 936849889374634032) (lf 598033)) (node (lf 24741897609229) (lf 442392) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1103473178103300116) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007699) (lf 8191246162823429537812) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 85770967105564) (lf 7674737355146901635140) (lf 7748434236364146507923)) (node (lf 483379) (lf 1008892084881113116) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 1103512763877933126) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 8191246163922941165590) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397517) (lf 139646432886795) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866543) (lf 119852807913526) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621381278) (lf 7453232280287582666764) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408153) (lf 8560036935707285307424) (lf 3408153) (lf 3408153))) (node (node (lf 2885984291) (lf 119855827861590) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 13422477384) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 6125012668180596998164) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 8560172045895129923620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 1044953872617766960) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1008918473160097816) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 134702523744288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 6125039690877872898070) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 1008892087498440732) (lf 999917878491463760) (lf 30238650343447)) (node (lf 16644571321) (lf 864785692227010604) (lf 16644571321) (lf 16644571321)) (node (lf 16644833497) (lf 7305577262904345001996) (lf 16644833497) (lf 16644833497)) (node (lf 1153061708850118846) (lf 7305631313796454940698) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8117288054694580748428) (lf 12483387450) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389105) (lf 16643981366) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 7674638245168773726220) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 7305766425083811184672) (lf 3244321) (lf 3244321))) (node (node (lf 303139) (lf 14630871130) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 126457528238156) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960203) (lf 7453205263087864905748) (lf 16040960203) (lf 16040960203)) (node (lf 3457357) (lf 972874287675736102) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p37107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27295cc25905a54ade08d8106a56b02ac16952b38e5e2022958c0ab014a087a939c11b24e51d063a0809ca54b4a9404e485b90ee216c33352af88321342956c10117494aae01e840d00c54aa605580a523d54a9e1b782d6a54b1d1c3e3c8470f8d47e604e91f9038d4a8e12c82cea5430e4494fc27b05b148ee156923aa3ff004c04e91ff0e2d4a7641a8796a537033408a5299815e134208ac05502294a5e02a80cd25211f7e42f87dea52b07ac1465293819a48ba088c05502214a460d0810e8fd31f2c3f4528f86fe0b5a946c69f06054a2e06680f6a443488404e5289809609d40f582048e871d0c04e5201861602749008124a50f48cc0e05285816601ec03192838e5e1ce2940c0cb020909061858240a4ff137429a850aa49f015c927527d81560b5a93dc06b048149e61628376a4ef0d0c1b95275910a1ee643b87b8a4e702ec0c681c1020a49c63ab877ea4df211c3ca526d8d760c1a935c80d0f961cfa1f9c059093e0ebc1f95269809e03da933c797106a1cf2932c27b059d498e15582d6a45301bc13d9228a4c321943e8525f8f2e004c41a871aa4bb09ec169525b8556087a351c6a324b31b3c431887710e9495e3d4878d90aa1e3292ac6bb0605494e02a80cd0221494626c91dc8e4b1c9440b524f855647aa8c6d18d0ad1493634186a2a4972214412c8771049492620d84cca48f0b2c1b9486590ce21923a4c7490139491640f883f1111204643b8810a3930b7c17647b786e647243db46ef8d1a14ec377524385be0baa920c2e106960c3a440c8831102475a91fc2df061e1edc44188610d4548f625180b0a47706a41b651ed813e47b2917c055035a04323c4c2df245d18ae3a38789013a18ac10d523984861e4604e91ff0f211e3e437878ea46f02b4057836ca46b07842db821a8f0f217c3c352338efe1cbe42f872ea463027490b810aa45f0bac8d9830ea45b220c3db473790e21cda915c7290ddd48a60258088a44f21c43c8522583a20e8a911c18b029e027403e92218e8221bc39a471f8fd2027438f874a8e8b1d1404e521f813a0f9c3a287e590be1f9290ec3ad09e20faa90dc075243312740585215a42a02723abc85f0ead485e3ab885f0e8948563a391730209484e037816f23d91d4e4378752a3df02748f7872aa4230adc907c057043d48364238768a4171f843bd520985660db2903c193020948164388764a407129c2b047e190de1f82900c76523ff21c43a151fd8ef6070a8fdc0c1038202748fcd1ef0ef505160388144a3ef0db415683a2a3eb033408647598eb2211c3c451f38ea621bc395478b8efa1d3e438874e8e3b1c743c551f1855a0b4a107c78b013a1c743a44207840e006c107414980e203540a451ef90de1d028f6c049011147ae0f4821e90a7015c15b81e904411c8e3918852a3d3447435051e7855a45128f2c059075e0fda8c8c6ed0e532204394887390e61b3a88fc07102910d9e341911e86cb0d9c05583648f6b12fc2f491908e4f1c9c3da51b3a3661eda8f1c1f303ea19f28f0c10123bf086475351dd89ce476e40b86a50e4b1c9443551d9837215a28ebc6832369469e8d387b6a3ab218c3d2c8770f491c8643287210fa20dca8e9c2bd06e5474626b84e6a39f02bc2af51cd907a1c943ea8374a39707bc01951c98e521f328e3c56909ae20ec8e2c81309cd470e0258208a3831a3c37751bf837a0dd28dec7cd0f5f220c3d751bb859644e28dcc567236f204443b8838a36b1b1c37751b391061e8a8b7c2ed0f4f1b3c8b787a6a36314a437251af82020be28d6c2dd04320bda42ec85d0ccd204e4338812a3571a5c37f47618e4a1d828d4c82b107e1efa411c8831045469e4418860a34b07442cc51a38e421ecc17c51a18cce209c433885ca33f203c40dc883103546763b9919b90ce1e9a8ccc695020213d2898c66b2261465e19a86e4a32b0acc12b51938c3e14a4220847a909b1b1c375864f1102220c42651918d42463e2b3918d90ca219c41d518b8e0e1afa8c4c68f068a0bda8c3c4d709c9461600c802f07a1460e1ac8324a2830edc8a046c58e1a1b128c0c0f1005a082a8bfc32f065145f6385917b86661b928bcc0ad03a945de02c83f2a2eb1f9c8b9c8470eb1171e2de85c70cf904560d78114a2e3028c0548032a2df219c43c41ef83da07bc33e516d80b212941f9516b8d2e155a8b4c0590d7a1a641fd5167895e02c28b2c0d309c5458e2968480a2c312848afc1a50ab11b0e34c86c2a2bb00bc07c482f90de20ba8adc0cd01e545662968484a2af02940eb515589f21b128a9c6230dc9454633f86c4a29f19fc34b86c0a29b15fc8a5c4a109a1452616b80ab03ad451e2fd85f70d3219f28a2c39105ad17ce34b869b0be5450e157863ca28301d42528448a27f16342c286e4a27b15f42b986e4a27706940e981d50e2215d4372455b80ea0ec489d45578ab602b42ab513b88be127422451398d9e0dcc43a88770f9d44de311866d226b14c419b86e4a26719b4898c335225f14c4372512d8a1244ae3678823110621ca894c1f104ad449e367879d10aa21ea892c66d0c4614b4372512381a603740c05121898e02c288fc6a30dda4476430911b9106220288cc6870d49445e06e8142a22b1a2435251138c360b2432b51118d960b8419e830c844f07c41588226a21f1b2429a84dd0a11) (ReplayFast.packedGroup 6 0x2c29bcc2ad03624b9a9b5c1b126d54dde31e93758b46184a98ac18b262941761d383e4a06318841474ffd9ffa40c482e531f835a015498f5373838601f49b8c7370ef94dbe1d983d4a6c712bc9b1536d89560fea9b5c2bb22cd4da625583f8a6cf1d4439c5365895645da9b1c6fb26914d8601680f6a5bb097c96e535f806e02cc969507985be0c3283bc45500f936c66d185b31b613ff68188ffd046641dc83c52558062082a83bd25520ed4d7624f9176a6b70bac3d293598f9e0dca9abc41722ed4d563ac821aa6a7068c0895351850a0a0c372438387061b929a7c3af22ed4d3635d8500a69713c408551fd8e8247f29a4c2bb0c794d1e0d88558a66f4cdc1b15031845e40c29a2c3af07f54d0e99e8768a683008c102533f848a4cf61848362a67716ac1fd4769824a1da41224f959f1e123c2468f950df63e4a99cc1930e863994246857b1ccd4cde15d86fca66b0e9c1f35333893e0fea998c47501190a2e3108288850f0a2c3708286a65f0ebc20b83d4a653187c372503184764ca4818532d84b2081a995c1ad02254ca6804925520594c9e01680f8a64b11c4046531387fa101481083af07a94bce94e8242a5d3188414652dd8082077c969c07b24ce090a1dac6cf0fae0dd21d9c3b5076619f2965c04b050a11e404652c7832e1d02379c2bb0de60daa8a7c707229d1ca639486eaa47f054491f52c590ea4b0641a8566a57b200443a52b7883a0fe2942c11b240d497e35d85f8a483134498984cc8f87091491387c2a47f03248aa453d833a14f23cbc29f0f2d48ae00e915ca4471b1c915521d8d1248fa315c2a50c55470605a9222a30301ac92f516989224b728aac29f258909060358240910702fc965487f80da4b4a43ec2a3258d21ee249921c90f3019c94248778cfe45a2438c04f230121be0c692f290cf0164974485f831a4ada42ec48b2579216603392c08f131b2c3c448558d964902425c04f04090d9e363836690931b1c8e048438cfe4552286c6c90a1914263648508824b01a4092407f80ce01fa121c06b0485049e0348126825701a4095407b80ce01ea21ac06d086904a60348128886701b4219407d80ce01f2122c06b048910de03684368dd71b1c375430d8d960c32287c6c90a1d142e364850a862b1b2c18a43138d960c4a188c6cb06210c3e365830e8ddb1b1c376483f90ce217241ec86710852076433881c8f67219c3d947fb90ee21623f7c8770ff51e6e43b879a8ee321dc3b8471990be1c623a8c85f0ea11d0643787408e2b21bc38a47d990de1fba3ebc7d90fad1f063ec87c08f5b1f643d647a18fb21e823bcc7d90ef120d641f883c905720fc415481f907e207a40bc83f102d200641f88008eef20fc3bb47ff90aa1ffa3f6c8550fd9199e44186668f971f2c425480d8f9620322d0c8350b41211e41a88489067211c4194781908e1e0238bc8710e2d1f7643887dc8d9f21fc367487590fa1b3a42cc8750d9d210643d86ce8e3721e4367466790b2199a2d0c8410b41004e38d80128e331c6400947178e2e004a38ac71500254c8e1858195053e0d32903c0cb240d4c760c5931ca5af127c96b525b80ae496a93fc6c924fd1bbe36386eea32b01cc8ca518b8cfe462a362c67f0d891b0e33f86c2889301d4224408d80de0232111c0570445088602b822084af01cc12b512980e644a235ec67f0d790fd602c83f4811701bc045408980de0222047c06f011d043e02a810e8d7f19fc35f46c18cfe1b0288bc071222d050e0388142828301c40a0414780e2051a1fbc05907ed0fe602c83f8a2db0edc8b6422780ae089a990c7090dc94c7e15d923ca3eb01548fa531d80d203240a68124821b01540d0810d00320314987531b8b4e00ca98cc47109994c5e3d4879d90aa1e7298ac76503814c4e23a913ea623188c1998288a61f01bc962814b011602240ea81d30c461c4429683330dca19ac30952918342044e02a811282ff0154948417d82fe1b8c0be530d8c460a22985c0c5019a4b1497fd2ff029e053468052ff9a9e05446ff479780d60c2c1228797106a1cf4962800300f54b16035819506164bfc092476580d61e043be884710e21e543b292c4a503065417a9280a2c315fc8b0530180d24c02952c6e70aad14f629e9231021615043ad83a106a514f629f853d254a0d4a984c069029605bc09280c91bad4c1e0b7804901f54c160d2857b03a94c0e2bd81da87f701641fd530182564bfe3b48244a5fb15ec97dc1a50abd49be8bc855e8f930cbc1934769a4de1da21d0c8350f910e661d086d707314be680492f785ea3af23fbc7cb0fed4bd639a876390de1d8a10fc057005a087a979c0c7022e0412978c02f07ad4bbe03881ab25cd47ae02b91eaa5db07a410547918f2209123a3c4ab0bb902763a3809ca5d70e4417e52e9893e02c2973c4a101614b9615782d6a5c70dc40e052e180d648c296fc7e10e554b76036871f257d4b6e90287e2a5b3052c0e952d780ae106c2e583f8a5ab112c26652d3875a10da968c7e30fe321c43f852cf80e60aa40585217813a485c08352cd80ae0aac05852cb88161302963c19500d24b1a964c0af05a54b1e06582f524614b16122800d02494b0e29a8ba4844b015c11252c1806e01fa95fc489075a4af620283e6a577162426851c384f6470a92fc03b03be497c122474b8e96)) (q (ReplayFast.packedGroup 6 0x32492081e1061609143c98757250245540a59229262a3a5279ed02b1c1920fe0bb883f1b5b0e5c1c786e4821b0784086483f82ea44fc16b82d9015e021c267478f893e0fd225ac281266112ce0c28337059d0d2641f88270a110d067fe834106924dfc821445b89b214221a4c34120860d0478b904b032a0e9415180691ffa08ac7db902b1ada0d24027845b09664a049458eae896700dc3aa91730e6e1cc404e807d00c6121c22583fd09661334828445b829e4bac7b143499f6e40ac6b68f17032a0a8c715815106924a047578f171f6e40ac6b68e2b02a201a43c78f631b5a09649c48151019200dc034877f0efa1dec39787510e6e48143a0806301de01f409284b5248618741e2845b10021eaa6d6c03710f201ec1fe87350e761d043c08487096a070c828856309a11e3e1c881a1271e074a1a4c0370eaa1cdc996807a86830e947fe81e1053a0d0415683491b5a34cc01b82331e7a3ca41bf939900c61cac3c791809b5b0d24156822b1e063ca41bf926486930a740f0834926fe363415682d7055a0e147ba814f25724d7a6aad29d230112d625a84b326e512e61568d551b5a0b44247848d1b6636bc37d938087bf12343a04349855a08ac16b837f24ba3f321a0c3a5053a07847fe84b91e5e45241ef818f1e024e4c395878f048a0d041a48f290722294a9c9cd33006e018c1198f3d27323ca21efc4b91ffa0e948a48f2f27260f7a9ccc3fd269a3ce21efcf0104563c0c6998037053a07841ef80630e561cc43c78781048609649c4814b02a637b49cbc04f27390f7e780822b1e0634cc01b829d03c201ac9cd83df02964e5a1efc04f053a07849cc8e7905ea0f7c1218259273b4c9c42543df87fa0a740f0806b0f26489c3ab87870e86042410d848707be16ac1fc8f32a7373c046998037053a07840358ded02a64e5e9af825927120ff43be877b0e6e1d0403e8487089612cc2668f36a7274bac794514984564522950c38b0dc931a601b840b08aa018c3a6d28300f912e61d2829d03c23ff411584b9032a0f743a68fd921120e4498a92a102964e4c6cc44b9874a08ac14e81e11ffa31a425c8fd9211236649758f81029e4cb49af539582a24e4e9af939184b20b6225ccffd074a08ac634829d03c201ac18582450f261e54913929d0e5e1d5c90687810e861cf49408487272612e49ca9397270a000c0319391009e4a2a9cbc14b272e4e66027915aa72f35540a78f50a72b121c68c8e89006e053c0e1806300fa158c25a83fd0896132c77144b9a5fe4e1400180c900c634046ff83fd00fa070c22584b90ac6132c7315393874a0a740f0830b048a1e4c3ab92810f2a1f1c7fe822b18d24e4c816929705fa3af29c9d29f034248fc96c8391262a4e3e0ec852f271b061413c82d8a5b34b646c6531583424e3a91fcd55247e383294fcd19247e375a634cc69248340ac7ec4c69853a0784035830b048a1e4c3ca92270e5e1d5c90687810f8e1d0c940938d18d249049c28129018a000c031931506de4a7c9c8c3fd090e3d440e18563096a13447f3531586164c541a78541022a3e4a920c14b24523d440a68e0d019a01240794c6980aa121c03781a101620abc9c8814b02ea4e1400180c900c60ff40b7848718d239a424792411cc54e460d092291f9a4e3e1c881d2a71b0c2c74a922904f6052c9848e89271307041b782d8a707187c3095343a37a0dca96cd23f1c79479e96c91e6a387470c3a15181a3020b3a99fc18b03263a22989c29d03c201ac3a4929d267d479e0d18385055a0a740f0819301964d0a8e1c2cf244e460612c8242a2933c0c815c27b040d406e1c88f28a02b0abc1674fab855e0b4a3b2d155019238f23a6c19503263b2a1eec19503163e021d2cffd07ba0e946af80b3006e3fdc7858ffd202a0a7c185819522924b749c387651f561cd4395807b00fa018c12c844b07fa1d3470f901b205646047ad931503860dbc2b182cf015e132a8c0cff7202a0a7c1d28d5f0166452496e8fab006e3c2c9c3872b00c61cd403e807b04b21d3470f901b20560ff4225819500d23ff426680af090e0b3c04e87c72059406e027840b2626406a3a6d3870e9a032491f80ef03ba0f1410280532035452678583a51abe3ff40a5814f1eb640241c881d301564512816c36f07224c8c94b92f8874b3ff41d283dd855a4a3c80443a5874a3fdc785901527123c2c7fb83dd1eb6405414f83a501760c2c98a836f03161d940e193870e563ff40348063205a4a7c7d5502d87fa158c0ef8245244e1d0c24384b509a240aa1eec3a51ffa3fdc785902d02de387c1ee901520430ab41c282d687bb03248e19154874b3ff4804937f1ffa052c785902d1eb6053470f80490112096405d818b24523eac01d8ff703be01a480a829f061609043c992270e5e1d0c03183a5018a03ca1d2c3fd090e3fdc8c083a507ba45dc810502d9ffa40247fb8f0b194a0e44817902b017e40b48f39014a05b48a47d581df00d20a7c1858195048a1e4c913872f205940be8a482d90b1a161413f82810dc940b69148fab00761d0c0319383205612348169305205d4e2e0d88362a713000c0029154a70f0c2c14f87630f1e4e140068244a38707740ef91c31f554e16185819502494e0e1fe8ca507220b5c16c80af04fe49029c0c2ad04fa4dda9bfc37f26fb0ab416b537b86ae) (q (ReplayFast.packedGroup 6 0x1e043e3879702363b947718c750f863af42458ed90b9a49f41b7839307160d3c37381c50aae14146588128838b31d42b18571038a1b940a5814f1a320a048f645cd805e034406983fb0b9a173c33e479783c20a7418582450f2a1f1c3c987571f1e3a2424580cb05ea4c04085932306a61a3426e84f306ee1f5c410453da3ea0f7414e81e100d6353c18583a50f2e4314065811b05ea4c0429e8f928f2f07846a783dd074a121c66a836f1b32046c0db8ee30f86122c1578ed900b202c403787971a3136660f0829d061609143ca87c7090e3a2406582f526020d4c28286e70ac1353e7c0811b1d95335614e81e106160e9412284870f2a48343e39323069e0bd43738e890ac214140958129018a32c60a5814f01e6012468c4c798a0a4c02259c1e1053a12cc17e8cb08ecb3e3c2468f9289730abc05844b3996212cc1b7837f07ba1d9418583a50972091405581af0f2a48343e3834f18f21b9c24383dd1cce39a42a0812926ee188430f814b011e4bfa658ce3d023a3dd263cc0c9023a4c042a08f928ecb392408e8f80897301541d28487021e009c00c80c5261645540a580b1059a0222259c4b31d1204746eb44b38232046c6ff410d8f220a741a08ffd021a12cc6f68c791e6e406c25c80ab015a068c0d081a51e5e39e479d87651e72125c2c484d108323cca63cc4b31bda0a7480d8c791e5e068c25c4c79a0360a7463c84b989723ca263cc0ab034a3cec2468765034239e23b2c29d03c201ac0cc91c2897331e40e981d9029605bc0b981711c3e34cc96e8f02896704649488e78821b3ff43c88341021a12cc9be8ffd06821e4408684b3097232c43b2818903420694844829d03c201ac18592f9215a3a8c75e476583c2074c0ec814b0b121d9494b8ebc8f2f4a8c3cb4cb1a4fa0a740f081d303b2052c0b7817302e216243b292971b311d960658fd889670a740f08385096512e67fe83410f22043414e81e10eca0e140d181d302de12e41c281a303a6052c1568cb11b1912e608683850346074c0b8817302de052c0ec82ad053a078403592931b32064c8e181a3070a0ab40e9810d02de052c14e81e1090e08ac16784b904b24d7a658d2a326bd1d963b28cb124fa074c0a5908903c2455406280cb021e3af2658d27d053a074c0ec814b02de05cc0b88cb119aa387c6a74cb183c206541d2915501964b946584d999a3231d496e8e1f1d2932c694b87c39dc6123c7744765853a0784259c3910f864222086d02109661d940d08cb1021a0a740f09089061606541d28245090e1e549068d99205a40bc96c4d9983c2366496c44b3821a0e4425981a303b216240898e6502323b92259c39103c240b47ad81d303b239642c2806f09653d6e0f08189034206947ad80c902323b2c77291550b12052c0ed4f5b853a07840358e491bae3d6c7334ea381963a8a72cd02d03a60764433814b0b1215fc7f38e491cce39640ca8497074940b605582af03a607640a585890afe39a47f3c0c91fb345548684e699c9239a4733819509360e92086d02102191d966588ebc821b04340f0908925b2078414e810d21120c2c1228795241a06546588d990eca02ac0d090cf261248a23b2c10d211236640f081d302961d926ccc1e1053a0c2c12287950f8e06541b7834d25ee38f40d0810f019200649874cb1823238f2086c391021a0ab40d181d303b214bc2598391021a068c0ec82ad03a60dac384852f26a605d46588c7521a532c60d181930232398c732857b26261234733410d87220a740f0810d196239249ca8d9899630e441858245244e3f6494f81a1262a07640a5852f271a32c27ecc06b02323f64731814b2672076a086c3911fce0064025810d1c9204640bf8eca821b0a740f0830b032a433c12280ab0f2a074c906902d021a4c227f3c391053a07847f39265219e392466a81191d9643440d0931503b205dc0ba858b21a71b9414082d4a19f0a740f0830b032a0e9412284870f2a4834816902f03420694862cee3091a3b9a817c06f03a602c402a9308a05b04641158e0c9fcf01ac05582af03a607640bb81750ac63f9c8678cd521aa123c868858b0af61b948698281032e02343a0844b08f2201444190c49fcf06541d2930f0192398c2478e689fb3032c08c91551c913f3613f86e49f6f02ac0874f5b86163d4606582f51d4714f49804e1f860e1c34372827d05b11f0e18587c32059353e6cc92dd1fb132c68aa923f01924b74680483fa4fa074a3c8c3410f223d6c08e811b1c3e494c75143bb87760ee433e4791a0124bac7fe476980d60a7c90043a580d60a7c185879086833ff41d283410ed202ec05f80b31ec641446b68cb104563edc914804b096a20fa3b4c341074a3ff40598769229234ca645c58909a51da61a080b3017602541d28ffd0ed2353c6458f511b32068c1c2929323ce34627a8c1e1061609143c9875725024a5c68c4c8b9a02032464590211b31322e0f0830b22aa09140a587930eae4a0494f931525b11da61a080bf01760e947fe876904563d44909816f04f63f346458fe7072240ba3b4c3411ffa46043b44f51a0563d428c0c0bb20423cf69bf8f748ed30d0405d83a503c2024c04a8ffd1e7a3e046ff830b01921da40a5922904563d4279ec3a503c20d0404980951ffa08ac79e90891c7a3f3418580c92452052c3b44f3d9e7a) (ReplayFast.packedGroup 6 0x37c435d82331c054fd63d5881723a14fce34a810101ce13d48cf84e6a7e3139c9f7c2ed27db1eb440c53eb80de009c00b807101ee05f23c4c2010f114f9e9f382f51b8639c40a98d0ca7d3027c013810e8b7716ec33e53e780de01c477a8ddf02a634929f2c8410e46193a9f1c33300de005c039802927c3082c1474de180de01cc0388d271dee054c6f053db802e00a410553c9a7b21a826f3c8410e46194a6a4c6cb0ff5168603780711a92379a009c5a10025468e34493da9a934f246fc81511a913bee8d188869bcf379c77d53df84fa0b4a9e5c7ad27954f7603780711df234ac0a98de4a7b70be435293d98e4e21b29ebc2df22dd4f5629b850aa50700dc031928310b14f4e05082d2a7a31c8c42051c5a38a1c6a9e7d0c509c94f3637183a2a79721b43504de79bce054c69653c9829a053c67d53c785564ef29e2c04d01194f0e36893c183ee07e433e53bf80d60a543a453bd83d208829ddc08d066e022a9dcc495075a16dc1f553b780da124c3a053b5847640429d9c2a3033a1d129d8c26f01194ebe0d4831f02814eb634586eca757068c05853a98a5a119437253a7834a02c29d2c4ad07f14e8e15482d2a743127c266539f83d6095a9cec1a3055a0e141b14881910221829cdc05326dd4e6698a80b100e20ca29cac44f089a33f29c9c2c922714e3e39188688f871f0c1f2538da496142a9c4c6150c3e11229c0c2fd0d814dc601b844f00f94d7e2838432a4cf0974933535388163b4a933c07b24ce49ea99fc5d104414ce60c980cb02494cb61568362a63720d443a531580e60acc0585313a2824c3e30f860ea617031c0658cec8aeb15d40bb81d6a613036c88f5301875e013423c83d6a5ff014c10552f98e121bf297bc4990b5e0f9a975c1a725bb035408750d3894a434a96cc1a9063e0acc1b152d38502023295cd19b0fa14a961ce81730dc94a7e0bb9350a5370d2c88a911d236949062988087030d48fe91f83a29ccb0cec732523fa6f21662909c6272025480637791ed8ad2479e41a8888a3871c3c37240f581f6006407a518186861b3c3e08310a2eb093c693515580ce01ac8a4c61b0592449c1335117895e18f286ac619097a4af422e50d3876e0fd21ecc6210dc90f3e1e7801d07b1434642087230cad433e16e87ad05d5431640b8874a15b14dc2b4508989ae2044272506d86860c4282ac06700d63ca2829c6191cf1410e16e834505f140be3dd919b239140b6127917ea03707441ce4ee78a523b9a7fbc52b1fed3ff641c85669fef04dc2904fe78c8a1baa7ecc5370a193e5643586a49f2701a40368e3d09b247144134f918cca0c4a7c7c6830d493e0615983689eeb218c3524f63837a15ba7adc4bd0c3211727a8c4b10acd3cf630c887484d3019c03582689e770cbc3724f39a4c20dd2797c1cd01613ca616482669dd303ac0ac4ee78882147a772d22d0edd3b8e127860e9db31dcc3bc88651d971b3c32c86a484d308041344ebd8d9621cc16f922d06253abe12783229d471ffc4144e9585be0c4a73cc06d00ce39e2744d2590d4939e625e845c9cd31be41924e6780d2019c0dd81569ccb06d41ce4e5990ca1a92724c7110dc90c56170834b062938f626c850e9c5701bc0584e1f803208126ffc5290a4937b61d7841522ed36ce0e0937100f53666026808a86a70c2c1a94d55809e082a6a7c7370fc53356278887b22ea042a658c5a30c1931e614c83710e920e841a64c758a5e061a410c03d08060f9c3e1d2df00c51e5e8398795880641b23c8cdb30b6e368a2e6c1a701aa05022cbc6230905164628c91168973165c36a8590896701ec9b881c287bb066417a8104869f0a740f092d2868302e4021845500fd04a60a0814501ba147a02ecffd068201747fb81291ec6047408d8e2b24a63aba168c2d3015e13320e2c04901ed04a682183910466415418386bb20a504360d284b880bb0d0402e8341021a04a4780811d023637b49298e78825304343c883411ffa12cc0949293055a3cf408d928f1d7904a67fe83410f2204340e284b302520b4492981b285a347d41ee829d03c2353c18583a5048a121c94e873d05a2046c7728ee70936125c7748ed9055e219c20c806f099a34642258037029e01f2168c30b053a07840358e891ea23e4a094c10d07ba3ff41a08791038a12cc2e681af1a9e0b4408d81af1dca15dc0f0829d01560b5c18582450f2a1f1c90681af014a027c1b7834f0dce155c2829301025203140a5814f1a3201248f682810c261d962d4931a8b9b47d425083dd053a07846a7830b048a1e5490687c705a2046c77285770b9a1b9c1a781b70252173e28285588b9b15dc29ec4a10abd0b460f0829d061609143ca87c71d12032c17a93011f220d4c28285772549071614e81e100d6071415682d1031206b40d8853d055a1732168c1c509660b448fa82ad053a0784035933f0b9e14f608d8ebd218a14f22e7c2ad053a07842e6c06b0eca3dd429ec74906fe3552168c4b325360714156829d03c201ac99f853d0e924a7412182590b9a046c1688ebc8b9b078414e806b0e924a741218259055a3dd4168c37f05a114f6156853d02363af43e1837f0df60daa29ec487267e0ab47448f9501963dd41bf83690ac20c2463c41c58966494c259853d015a0f7414e81e1057a353c0d9830b074a14cc1228795241a)))) (q (q (ReplayFast.packedGroup 6 0x46c7bb541980b208ac7e5541780b25056117905aa8270054011820aa823159ca07c81b106d5036858940b81521342a04c4d7280e467c8cc51b18e1e19fc05480a705a6133c19986232361501e07491d0a7c31b749f054058e621f9c20283e5000e018aa01c6090c16174a0fdc6770cf607eaa00c0db01a2060297ac32f064945ee05c819702a2141c83b92f522f54ffe2958186a7f31f7c3f953e9895a0fd29eec5a30c294dd62e593bca667119c978c3b1089145ee0648151024d146628c911e824b478c9074005861609740028125000600348bd40058ed6483494e873b0482001403d512f866244ba933c507025545ee14a92669e5b064c065810a9cf70efc33e4e758a3645026f2c29d0435378602883d69baf0cdc0c18c75019e447a6e1cdc3147a03a456a4dc381ca03ac5454d1b912203ac459490393a2039c4814a1780ae088401480b093f70cb437249e38d361bf24e6c6850d4126de388917a936710ac999842e8cb7196c32e93f092ff14bc2ca495783464c524a6c6e10dbe060c0c080490119247e2208482923714dc2844917866e188c043828c920f006497848dd80ea01cc9ba48c987360af432848c3a00a100c80348bd8432404244dc6990b431c3c35f458380ba0ccc037807327b640c22b5c5330ad5017602e897e8413203c40d84f480bb227c9f4895704121c4445289fb00ba246c45e88dd00ea01bc013801700e203cc48b889b09ae039c08093f31b86375c9fc85330a0e160c291891e80bb2294483889f0e22500c45293e90b421414091805d117b22f4360405d80e201bc6958079004e005c27c80f327ba160c2c4857b00ba3cb2458c07500de00ac00b93fe80bb005c03a802b00e601c44a6805d07aa26cc45881011191168644f87112806229403a807300e2017445e86c109f24fa4037802b002e0f542d0852d0a4e16044f189b71186040468d45a1929a168245ec0a3014201d403986710d321a5c6f245a1a7d201bc013801701e616844f189cd136e230c03c80e7020233aa2d0d3e90142027c03a8071117a148c1b6857b0b41282e07391d093f7378450f49bb86761bfa104cde10412287a4cdc61f280a11fa104c20913dd232603780711a3626dc4cd85071cf6102c73a4209913e1c3ca01895727d201d4037807300e2082450585331c1a27ec464869702021afc36084fd084a108c02e8d1b142e26ea706c07500e214ac2914d1b9c1a346c2268d14937726ec29a89b69c1b113c2288ed09417082444f895727d2028c04f8a0b0ab2501c4674a178a625002505c33500de009c00b80710a5638324fdca1713f614ec5054a178a6a14fc50b48c9918614d4464540782023b0aa02c0a309a1500e05089298052483a104c89f1252009c00b8029041203cc44a82011c11500603a806f28021094211847ca803028c03a806f0056005c26893ff87aa11f29fec6770c254fee98d8568a7ef14b44a6c07500de00ac00b861f12994f9e0378027002e01c4706c0f7030937e629884809be71fec43191149bcb18f430a4de192521b2c4ab86890d4a218c30d87fa9ba318943764dcb9bee37940a78cf89b8b149c45e494d8906120426483d4916f250417645a1916e1684185894c9a8701bc03993db050d343616e80e505d9271e16e82ec914b0cd40378071114926b6423874892e737bc0a78cf092db343469282f51a592536037807127ce168244fc89f06051e9e3d39242928f218c3d2924292831eb443686a4917b01d4038854b0a4522de0398de1116e053c0a88df2916f3784037807319ea05346a148a58a5e07440c1489fa7d20284014920f117a0cd444f833527d60e041c8806f004e005c039802900e203dc0c286df0a6214ac1468205114a2734461891f01d208046e38e0505ea382a452c2dd116e22944b6893381d20bb4472d3ed11d522de16e88b711c923d607488ea91cb472417588e501d2080444d48e58402245a45bc6c90f5a22dc47a80e9135a239448b48f58f5a1b24458889b11cb187436748b78f56205c03a806f11ca22dc458889b09b208042748e0d08a233c2472c7ab102e1e8c3d7807300e223944e388eb89b2139a44fc06f004e005c0388933113e0b7c47582ed0f56205c07b8941030a14ac27384d9129923ae074894091cb0b8447248bd912a22f4499894105be0bb43d5881723a2251a44ac89501ca03ac45b4895912a03a447a48bd917a009c00b80f127d201cc03888b712da0b8417687a30f5e271c472c6950202372c17c48bd804e005c07880a10052483c9f4807300e222f4472889505c20bb43d187ab0f5e205c475897305c2046c6e582f90cb6139a4b9cdf11b8a0bd41178df906fe37d2475c895004e005c078809f00e601c41c081d500c223ac27c93f71ba122f645e82dd05da1eac40b8972a7ef392c17a8e2292e747444b948bd804e005c07880a10052483c9f488bd27ed4fe66e18ceb029e37129fbd3f927ed37466e58dd0a7f30b84039807105da1e8c9fc8dcb02020bd44f181231bbd372e6e5830b1b854fe617087af245a0c3c09189e3235f1a548d753f785c201c446182ed02461e8c6e18ddf245a0bd418748bd80ea01c445e852509aa0b849f849e98f56205c27348bd85c2009c00b80f1013e149c0ea88bd05da1eac40b91d113d122f617080a10052483c17687ab102e474445e81b91c02) (ReplayFast.packedGroup 6 0x78e0f281e30ccd51a601080150a6203e2484c90903762652a33c7f10f0951968198d5504563fa22edc7a505e1175e2ed86710bad518ea198e5098cb009400a83d518c951860c68ef4a8bf428477fc4032131085e033803700fa1ce439a87570e82085c082496982a625a2698cd311dfe05446a64d3182a60534698545d80b2015474381191bf93f3623b8fcca8b71a0c375545188821832a26c27f059d512e3118087090950e61d68432a6cf218c3d282ea9f5f02940ec89d492d301f49b380ee8adb15b47d7896928721aeca2580a700b2015c202900705ae505aa25cfaf12d250e4a2588ab0d76029c02b85f1114e0b5c4a782cb1ff1512e7d794390d7625a40528021002a0764a1dc0f713a950e6a1c88cb0232046c052896903b2008400a80f7284d50e605289691196076402b805528723a3c1198e7ea873015c02a8021002a047407b8ddb046637228c5c697231550ce012801507a9503e198940e92d325a4465519f807a018c1e487dd0e593aa602c8405081639324eac055286d25a64ea8ea91f5e13f42f889689d6b101420590949d533ebc4ea86bb00ae015401080151d3a046407b8e189d37353c03e49d58e1e15b4258805900ae01540108015287210a41e089d501ee3ad474d823b1d523aaa74dc05700aa467c6e48e9b023a0e4473f519f80ae046c08c94270722385a75ad4390e1e01642b684b108520f044ea8021002a03dc02a8233045e3aa475a8ddb072204747474ea98042005407b8ea900ae04647134ea98042005407b8023041604641158e1493ab1afc340869911e250cc75489d50b6642f24eac95913aa27c426b8101233d50e627e8faf919650e402b8015004650ec1059451289a512c7d75451845608bca2883911f8151662f8894ea8730bf4a1c48c5897e23129adc2dd26b5515e3e78fa985960dda410c3a71041286602c80571f5208d47fd496992a6086450c456d8ada25a4a29d4570456514aa2bc0150046082c05382d700ae3ffe7ff8faea8a708bca295455a06608bc83d5453814e005401182d704163f02a28c055289f3a5c08d8f52a89b015c02a943f9d4e046c7ae4969a87e15b402b8055002a008c4b48ea70416232c7d7811b1eba512e1c88fff846a3ffaa22c9d5043224f2478c0a9014a23c24b4c56d12d20054011822b04163fa24b4d43f288a15b44b45449845e3aca4b4c0150046082c05480a50abe25a4a23c22f04563f02a22c56d00ae005401190390456082c7f6544385ae41f24a7c94f113951062f8943ca87f15b4a1cd439216d50f64f88219128550e605480a528721c1c2af543981520294a1c543b8152029402a90b71d82046c7bc81d90e1e50e636088f18d2e157a2b6c0a9014a23c42af856ca86f50dc08d811d1b9d50de6fb81191d01503610d875902153736010801501ed15b62b6940d0d763732a06c56d2819441608d8f7aa1f702940ec833503a93bc676181191c8515b647880a50152157c2b691051d52015487d82331de143ee47880a50152157c2b6910521f5443607489c2a1f73aa408c8021002a03dc81fc2331cdd3aa602b805500420054754811901ee3892813d0fb207a409c2d7903ea1f7443487d85b121f944362d985b72219441635d8425216115b647880a9014e02942b694370b5650e4212863d0abe235c3139104a87315b447880a50152157c35d940ca86f15b435d88f10152029446885f109a2157c858543380b242922b6c8f10152029446288d728662274a1b870f0b4219d445c855f0ada0cec96088488adb2314052908f069622841968325073a04840da81d50ada04dc41c88bf104a49faa1bc89d11e2235c05480a7014a229c1b583450abe423aa1ac6270dd550ce47888d7118a1acc44e868f28664b04375543380b2015c31285db0c4e2342960d2c1111150c61b78924a85f0d14424942d86e650763eb888aa837005401186230419490619b9240a81f14ac09b8180a3831e9417651b1a81e466241dd19b1075373600a80232816082ca0d494f84322342478d1c10d7623c2492c0a705ad23c6a0e82fd12d224944a78707036a23c44f2c359139f0cb41cf494f8042005407b805513ca273c4a788c501d204046e6823b1bb523c68d8856710721e94a1688f1248624bca04896ea85b490c45051b18042005407b942d03fa015c115942e9a37240c68d49698e0e1a5c05480a523620dfc2ac870091e306d438388b3138624f44b481b90d2a0404170924311e21e8c19a87af10360be48cc833b09ba0e7c8d889c8924b507417e8021002a03dc492942da85a2742492c7070d2e19fc05480a5002a008ca13839107020e340ea87010ab214ac37284cf0c46082c4928e0704763852492c201124950be7138e05046e385aa16c0e9119550ae4b480e9114150a629586e4a84f015c70182331be1509671a82331c2d508e9f691c8a33f13d48cf84e4a83b504ca0dc057283608e47d6c2331f59506e02b903504563faa8e0c7070d2e19fc05480a7014a016402b918b09fa108c212941d213242c4850900b0ab208bc115803d20be3f3c169827b04da506c13e8d8f208a1b94033829d0a56144428981d521563cac7bb845109224702a0dc0572016015475f837b071e422ca0d82f51139508602c80551d76046c7b9541f845e08ac7dd541d80ae402c05382d7045e417aa0dc0551d7e)) (q (ReplayFast.packedGroup 6 0x401c4628eb50a5e31d4a0c92cb1c92499218dd37f07fa098ca2f8c670816103c18d88d9018e50c4639431b80b20ff402b831b1d51236602c805511b131ce02c927305ea50cc8614c67a8be1fb4131805900ae015485090231db6031c492836f06fe432c9394921a8be098c08e889091ff41cc81148d99dba4d34770431ba69a40a2141c5290901085e3f6826300b20ff400a86e10dae1b74371831b0b2a085c47f814b029a248420588d91a6202241418f27291a2862490c0591b4a31cc79a48ff84c604744488335066e029c68b48d98dc20164012801528ca31cc28d917b1b3d085e3f686e30dae0c6c2ca86e104c6047407083fd014a0094010801500ee054c448833102fa447c28d91631c42102c1e88153023a02ec02c805700aa406476790dd018e06342278489042d12ce34384f3103e3e5218dc7ed04c6047401c831b00ee054c49084b3097e015c02c902311b208bc9a0827920e10c6e3f688c50636098c070805918ce05f46988da5097e23fa633c6e30dba1b5c3708e1d14324a8464448d980b2015c7f090228637016402b8c730636357446c822f1af5236602b80591aba1b8c36e86e1014e4a84167822b04f2354a462c7ed04c6047402c88c521410c6e131815318e62484370811d0072029402c8021096612fc7108141065e0c6c46c8c67209d388602b80592046029c19b8335045e0b3c8384d8b8e6e01ea259c18d0176029c25988ff04b20cd468bc2cf26822862490c26300b2015475d8edb1a2e12fc4904c73814a008400a816b28f60222490c6e1014e016402a802302a623fc198833704ae24847568c6784ba097c6c547ed87fa02a405380a500b201543f6818d0316063c0c88ebb1cee3b2476f8c6728ca0de418b83690a961342633c7ed031a015402c81911dbe31cc131811d01c20ff4710913d0ae6517c633818711211fb61fe80a90fda13426c5c6e30dba01649a08d8b1f7d3226053944c9433521402c8a188fdb098c08e80e1002a521c3f6941b19124eec44880a700b20054011924105a60814a414c8980b20ff402b8c891946374c8124c89a836047407083fd015208bc1158c891ba6224426680a700b2490423882d30f2d374e2c08dd29913016400a8023041632223f6c263023a03843f68c7528be22423f6c263017600e43be873707fa02a4a3687ed25aa01f2a41d4851433520c50c5341802a4d026c5c0a725420b3a3f6c6e30dba1b8402c80a700ae362c6ae822f0fda35eaa36c0a7014a016402b80210296054c6988d5d028208bc196832f28d9521e2b18263023a02eca2f81c2a8db0b3c6bd545f84c6506e0a58d1aa6e7054c9b953df80d6078438b5373816a01f28bdd16307a13a7e07787518ea21d9a72dc04722f538c60a993729c3b00540119351040925a601f80b512d1374e2c386e518cf02a4632c47509991fb695082d684c7016402b8dd304c6373470e42639ba6319402c82630fda396c2c0858718ce38ec66386e5290e00540118337040a5062633c581014e01646e68e9f18ce4a847184e9f85ae38c61178e309cb738843f6c7ed0816374c02c8dcd1cb5098e13187ed0816397c1fe80a900b2517c30f84cc84c71fb42068dd328da029c02c822f045641d49ef8fe480ff098c03f4e0f8b12502a3f6cdd31cbe31941fe80590fda437c2078059212a4d3487147ed87fa02a426880591cbe374c02b90190466397c6e9805900aa3b3c63285891f0a046c258909521c6104435d87ed11a621a43534dd380c2383c1fe8c651cbe100c2028407293a374c749c4f11171374e054805700aa008400a8eb918e23b446e98e9f1dae1aec46984d10d4e14b42c388630f4a03c48e488a106621b94115941b1d25527620284031cbe383c1fe80a900aa018445c84f1099a3b42a4dc7f1086952661178cf6a92f08bc11a8e04a92b08ac703548d924a4a861c992a0a8db3194a34c6bb28d951960528021223e43e619881429cbb38ec2028e3e98cb31941fe80250042005487c852d0a5e0f4407c8e5ca1f343e463283fd0152132c23694651cbb016472e84031ca5519663283fd21f202a4a3484caa1f30164011948d28ca43e4754546580ae008c2029464a0e708bc8384c65a0e60ff46328403292a0ff4a198794a92b015ca19901ca0e7016402b902518ca01641179072a9271a848ea82eca92308bc830548f8e221b941c6859298cb3734a4683fd014e523c2018c651ca6502c16b9473136e0b4aa47c0591cb9523602c8e5d080a39aaa45c405215d522620284072201454e66b80a9014e426c16b915309991e56117879483cb0ff40f24cd7a866335a7f0c22b1fc151ce0549472a2a70e2c8a982d2a90f008400a80f8a90b0af41178a18a90708ac7df54818e22029c20294430afa249483d547f91024932a3ec025002a14b41e8547b865e0502a3cc38b05ad51de34b86bca8eb18bc37f547388de1332a38c0a705a5383e6e68e0ea19325048e4506fa1924dfc837546f84563f3aa36c3fd0bf551ae32e82eca8c7218c3d289c6a1970bd486550f99aaa08ac7f14ea980b2015c8124e55a1e2103c87c4e0f9c1e016472a8e5b1d52397e1fe94329cab01647078e5f1c4215dc72e4e2187fa502a707c3fd1caa502c2028e212826383a710c0570456388272ac3fd0806101472a94630aee50cc7294e55a86639520f2c0a90999) (q (ReplayFast.packedGroup 6 0x1b245044d6f941e1b7c36984b11d9a163a6b3c6df0da601a4036806700d635bc25885951ace17fc3008d6d02be3c5a6b3c6d31ade1884370806700d61bf438186750ce20d7c16a8ee106523cd46ba86491acd3b86034806d063e180c79f86491e4135be31086d300d201b40338ee10dfa278c38186750ce2286c1af8d6f063e180c1138d331e163cdc79f85b7011a3ccc00a894d093e255a6b7ca1b0dc2019c035861506524c4c79a8d6f1aea35ac24e85b72712356401882209e6b185431086df0da6057c2ca849d011a00749c44ee18c420194034806d00ce01ac2ff86010c6e18d46b68f17011a04bc00a80b09dbf3a0c22586d30c2e158c25e8e790ffa200c3ff88650f423b7c77086fd1e4f1804036806b0bfe18d426790509dc3185c033806b0c423b5649582670592264a768ce830c2e3b445078e790ffe3b5276fc6171dbb21043638a229db71b2c4204ed78c2e2104365897c9dab1b84369861710821b1c365897d14460d6438187010c023b4e33a83229da33a0c36f86d31d9a164c0e88ecf93a6112c07a8621011e3b3c07480eb11253b3e036806700d633d43018d009d9b3a0c30b89a1919a274a392c725223123360368067119a268425d83c508ba1ff4409918713d9233627c8a1d119a27b4756c68723b6501a754c621124d24ae340869b0d2e286c49585e10d413a4e43286a09d1b07444bf4e7d9cfa283a743c4f913413a163ff845c9d07187c4de4e7d8a9627f273bc2ab044939c601680190415397e0f482229cab4e243074e498cae4e3c3534e31a3e6018a6f2c1e11bc9388638487009c3b013c07c4e0f9022139a6e9c5e1176136ce202834c9b4b2f740758acc9b3f522472a4d7b8bda17ac5f4451981ba14626bcc68323d21baa6a9c3a9089a10ca6a6c36d06d60cb41944d1f8b864fa268ac0dd0a3a447a663c1a925b91576253851b0ab931c630f85a7087e18323f6c20115691e4e0d6836a8f13093c14446638c4e1bb444387b3107a0bdc33185b88b1b09bc18dc04d0111085e03480cb032647fa0f2c05503ca0c6c10b83fd080650cc76941e583ca015418d8793042e0ff4202840728164d34776457d8a62061a18bc73504c71f6421a41e586361e4c10b826307fa15f420181e5062e00e42c085770b0e16242b1805501521b946e994731d0a3b5468a80bb023a064496a8e30862f0154a198c7083cb15dc2c480a7014a01540f2858d0316063c0c88e7d062e3b322c6c055014e02947468197033a39c47418317862e0de41b141e5880e162402a83fd03ca4d3474741e5880e100c1fe805503ca16349a68ed68b1b01543f6934d1a3d079608e80bb0072158c718844b03c915f61fe8217063650cc02a8403080a3b4218dc31b0f26085c2018405080e397c2be946921cd15f618d83fd1c1e098c08c821706360ff466382630232085c20384031cbe0c6c063879307fa029c02b85630b0e15dc2c087890176353480f822f0b1a15f26a6c26302323a4c10b4d1782be022a663ccc70a05335e26c84e4998f3a4c2b64c898dd644743524c73a63615ba2e7c5770b9d319e28d81429433134444bc5810b0e1b923cac0b51b651e269a68f888afb0634063857d0eae1dfc0e181c702a60dbc16b8d788b1b158c0c680bb014e00543f6857d0eae1dfc0e181c70456052c1b7808905ae32e49a88fbc8afb0f4c1ee906e86370ff450c8217080a100c2be90e528fa015c819826302321e4c749858d0b321e2418d907a8f13015c11790328b1b085c11794808afb28641318119042e3a4c63385730afa100c1fe80570f2a085c50c8263023216347498c6707fa100c66b80a700ae1fb4a39913d18e6229c3c48f5d05ae08bc7b4478982323224a32854b11ae1e2445083311a351e2609080a500420c240a08337112e0d0c3c44c8981c205f44488153029a34da639c3351a35319e1fe82170806335c3c990e928e651f4a478c668b1b28641fe82170806335c13181190f2616142bf858d28e6523c45c84f118cd163650c85850b1a085c20183fd00ae1e5680e91530f29319e0538057207208bca214a1987fa02a42688217080a100c72f90e4924320d42b748ff81d6270a46cc8350fa9231617a89428fdb02a498c4793842e101402b8793201608aca098fce8f27085c20183fd0152029c02b8e5f21363314802822b045e3f2482c82d305ae09f42688581136d1cf622f84cc87a7066c2788106842f016410b8057200e0054011822b04163f2a1e1c22f2051085e10b831b282628621a6c34d08161034879434da1be103c871431b872224920bac1750dc9085e131805900ae085c7b98f5906363d941a6947104f60f4a1a6c05900ae3d6401c8d4d01660d341e1873900f609649a083d384563d3a1e1c05900aa3a1c06380571eb20384a2e875707ba4dfc7bf434d80b2353402a8e87018e015c7ac80e128ba00e405380a50042052c698814106120f4c7bf819905460bd41ee875b04560e847a7834d06de0b3c12c826d07863d821e9c021014a050418480a700b20dfc9d78f6125460f0e02b80591eb2078414e80b300ce0ff4012801524f61e4c94e87190e7a216422583c307a63e1218dc21700ae01641178f58842f1fb410b805900ae23fc1fe805900ae102c18d822f2866406218dc059286641aa10bc21704c6016407080a700ae2484633831b198e) (ReplayFast.packedGroup 6 0x1cc19354e98aca41eaa73c2e305ca00caa35d46b29ad53961ac839ca9c707640c04ecb90da3b2aa70c7072701537e15a86fea9bb1b4c37f54db86465366303867c8f1703bc3c581c2a9af1c2c1ac8700a9ab14d47fe910ea9a714ec960945aa85b50b437654d184020baaa67c6270bc2193aa66c4ad22ed532e090850ea9930804a4154ad8d9252b23bcc77902b5531e3128650a98b14ec8ec54a3903a209aa42c70729093ef61968fbd0e16528a3bcc7730ef2466c367866105d9530e26e8508a88714dca2154c1868a1bbaa5fc2dd116d52f6117900a985f1a143438c2ea38706ec8e154bb8cf20c8aa5cd18d0d49143616e80e50a1a0562a5bd16d0bad52d61a291388e431c8435054b3a31e49329adc34526b5521e15e9486a96303a427354af80a60f52a56c4d9279d3dd616e885b1ee952ae29f8c24a95303a493954a78a6a30b2a52c6690cd6174aa51c3591da513ae9f784eaa94314ec37551e985ba1a4c33351d38676474a40fc835103e205c34684d70a7647a2a4fc4d713d2271aa4ec51d0cf95236a468874a6cf4d9c88a548d902e501aa44d3ef280d521e0da8376a90b1a5c37e548385ba0baa46dc52b0662236a73dc3bd1cf55206196917aa8fb19b437250cfa19e1b3aa3dc0eb24e551de025808aa8db0b74a365473857a0a22939c65b24e547fe075865b23fd51b60fe82eaa8d719d463d506f81d641ba8e3c53b238d4fee29d93fa9da73b4c3805469864606a40a1536785ba4d9aa32c0850519361e6dc8d870c9a3702a31c49d09a1517e8e482ed05ba2cd20dbc1bb036e2a8a8ffd1ff0d4951763208566a89b1b1c6394fe19fc22b2aa25c0ad06d5510e29d8c20a86b20e48ec4e598d063962a18c33322f537464458dd0a8371c1c7ca541983ca269a4d2c1e5134950161a28f38a7e70acc0d4836891b323641bb4ffd904a3ff29f4c1211d294f86017801d01ed4eb607482eca71319fc38686e4a4a303a49285373860e32129a0c68f068a1bb298dc12f03054c6638586fca5bb46cc83c52d58d964f5a8ead1c923aa4932895d12b1c794af634d85dc939b17844e6529b834e03540a152738d4a499e43187a510223d82932c66509cd3ef61ac8fbca4c31fec38d8863233651ac35052599f92139a91ac68b2869487634c85d2a40314dc29d8c04948703ac0748a42a3ff176c43151f389b2246a8eec0eb23b947a627284f307fe159a519c0eb01d228ca8eec1bb138e4ae41bb51c386ee498435050cb89ae432a8d5c01d0415460e33486e49f7b1c2c7de517b8cfe470a8b4c0ab03b1454e74a91b32485220644086a4a2530d0c5d950f38a760d0c0dd9200a1c703ac8e850df8bba17542f89176a19703ac86550dd8be21752865c68723b9430e0298484a0ef0f342425073a8c64452838c81920df1eb44e34f399e724452835ce371c8e1ba472150558c4e4eb2828c19f0161413e8cd89c6947703a40758a3aa05316cc6bc50238d8e1fec431924ca03f1b1c3418e88a0330aa416b4fe1837229c27e5c0eb1f9523a60f288e89f9713ac7e4d3ed05e13efe0f2899c9f7b18243814f958d2e1c027bfc0cf01f1075e0cf81d69ecb380473585651cd93d86273866505d93d6692c86a69e9f14ec6bc4f3f8d0e3a226ebc52f1bad001614c80049e6b1a3c94d4f3380a60f5a3b4c1950ed10e960ca83a49e4f1b2c90e4ee18db24f8276fc0bf280922f62f388bc9dbb12842674cd5833633521a9c29f06a53b6e05f91689b6712c46d947898c421e2203fc04100fd22c629688b09db3065c933491f8a52247a76bc0b920ed15d60d285749dab0ab49d54ed189ae4fca634c0b918d1090614f82409d9f124443f4e87854248d243cc03710f124ae295892a9d0b07cc1114d538912354a2aec1ab0ab9319e0d58c669d0700fc9b94e7d8a62512a73cc2af2289359e15c933e99670d1442448598166216263dc32d2305210e38688428a3306ac28c4c778e0e51da2c8c1ab0b21314638391aa93430ac4894492b826e148a46dc1370a4219ec19448cd80d201ac74a4803895e1e8615a80b08f3312ac6f6450da33a0bb222ec4bd0acd055e22e86c913fa055c22e892b0d961b1c3108e83089601b4033851b0a1a023c628450d9d06185c09b8c77119a39e4507445d8c2e4af40ab850d1d061b7c369861700da019c73c845d141e12c43cc81d1134216623cccecf1d05143630b89930a1a1b3c3d087988a1b185c74189930a1a188440186c70d9239f451148039cf2200c3bc87a11cce415446d450d9326185c2868799a0aa3aa2286c5331d06185c034806d0f321e7c3d0879d104620043678edb0a1a39e43638a0f125627f463bc54b026e260a495c06900da01ac63d860318ed1ff6363884082af3b440ab8d671326233431087fc919b1ffc76b47fd9d061b7c369861700da019c73c845d141e12c42c788cd12d6245476d879d20a9055e74186df0da6185c034806d00ce3a143fe845d096212ec2ca858f036a233474388f313b23b640ab47fd8c421b4c30b806d00d61ff440187ff10ca1e844c988411dba415449586fd0bfe18046594e858c423a0c22586d30c2e019c0358a0f097a39e43fe88030ffe21943d08edd1e4e3b5437e4d678dc21b7c6b381370a42148c6b7c67b0c060ca26b3ce830896185c03680671dbe283c6b38ecd108235bc7424ecd8d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc5038db301ee57d44ea90fb03aa14acac3917b21ce11941eb50e780b210a423094ee9b67283402c95f1281650cc1a6c34d1b66101c20190e6940f2834503853b0a6e277aafac8d70a7622e2af9c6972bd61a6402b8021002a477c4e1943d01ee22e40748e22a3bf015c02a853b2be6477c51455f380b2015c29d84f11452086481255f1933e14ec4d355ef945614ec4f955ed814a00844fd86e5066a0502af5c9430a762572af4c05900ae401c278900eabcf3724af2c0550466376aaf1c2e1067a0bdaaf0c1011d553abe1978eaea9773b8c12794ba9dc718847714edf89163b7a1a9c19506a555c608b95e0a9cb1c2ca724597810e165a746c52b2ae11e263888e8c816f0cbc3c4407f816e01fa48fc61f123d55f620d93a09f2b1c1c7ca52a58a5655f263cc335254911fe0c78c7888fb11fc36f847cabc30634ad247c3881600f4031400382363b7c202917310be003c00187c2abbf0b3405855cd8e12149cae653efa80e0b7c9f745a58b4a45da7cac6970dfa0aec7ca5185a30a5652aeec74b0f9618b2aedc69b0c761bfa9c7d38f0d49576607591c8abaf01441e855d58aa21652ae9c6ff056a537c19380db0285574607288b6ab9f0d741ad80b0ab9b152c2ca54e5865a5392ae5c1bb0ad1390672081191d81572629b8848ab8f01c403a8524ab8b19cc33a80dea9ef0cc404f80a106d653da002c0b70009570e902872c98eb0cd40e88c7494a30d0c52855af83620da27f7cfdb2b5e3fbaae0cf81034606a40c14bd9830e060c0679268970b2e145ec55bf834605f2a8fc22b200547cea8f91f2ab7b0b7cad855bb84b60dcaadcc205240156de3748fc6ab6b01c40398328a13f421484e86e9213d569e03a95a6ab6706c419255b186860c3aad7c6e91fd956b629e8522aafb04d4abe55ab85520abc30754e98552095a7b4d4e91ed13b5e0218ed6ab5306a488f4e1f805a387aad3c3b10065436686c8e0102363762ad2c0c7020d436608c811d1d150ef61de8448a0870adc1104bb98d1e410a5c2cbb9067a2e1283ec34306e93e767ce90d906e241f2ad1d08d216e1ba485d5129826214825a4d12916912ca61a18b28a83f00e403151538402454a900d201283e3e9aacbc2010479284e50990b0a64b01349925201846a565a884d10b21b61ba4884511d85720882644c68322392e3e3418c8896932e3c1a58b48980f480460355a1a01a08ac7e8559f868646d493a8310942742d4374908a940f284c503853513e95676831822f2021566e0438df8981f0d0c1864a6b867a29aa603cc070a7e303aaa4d549153a14fc54a4aa19542566629a8a9aab2f507c7fc43b385ce0ecaacac05101ed564e3d98886ab2314bc9c4558f81a2034c33e558d85fa1afa8e3c0e9238d562e05681d8ab1308ec1198ff88b2f14c42cb55878a56147a4bcc9790a7625baac2c947249950be165942eab071aec84c558186864152abfc6190d9d55f627085208bb7176c427557b8c324342617c6a1249a30baabcc6191d1155561a29554a6f70d549bd5577825e0c9aabac6210a5e26daab9c4ab085955c609b8524aadf41848578649217555b62c785990a9e3cbaab5c2ad06d555a6834822f202d5486a908872a48b1a3492286ea96db1a343478b6caacf1a64ab354a389ba528aab3c70d09f255962f886bca71b1a3429f84dd271a1baaab1c33106c204bc19254df86be537c1915561898a02c2aafc20126cd54365bf80e12a19557609b8324aab71a340808cb3248b491427a552590c621844358811103620d4a9248818d06220272cc6ef1cb2221aaacc6870d122d9aaabc79b0f9d555629b93d524962122935d26b0981554e3ec87349eeb1a247ba54a38d2a528a9f6d3ed09d1528e08094a30a1520ce04e88330a89554634684dd0a7e4e348da554f8e0e3e54aa18558a75b0b749d651eda3da46d2639c4bd18e55536074954b8e3645bc40992649d67046475955498a6e14ec54947d38fa60dcaa63c2c927261fec19d884f298e3142490c1bd1241551e8df92b905d955163d2875e8b7308642dc55438e0e31442578f94a6c3006c9b054a3a94613d2aa0c4a70ab154fe26180b0aa7b03a4a8654e3826e538aa9dc4bd21a154e68cd94c8a9c31a5ca7055378a6a15a2a9ac3bb07f519561638654a7df03a49f75533830207140c1553185ba24caa97c0530409082626b8208a23b1a9488e86ec8fa71c8c3e9552d895e1562a95c0d9022146c68d88566aa531a6c37f5527a946443a9c7d38f0cad54968e884f5022e15a2a91c2c70ca1392625e85eb058e39226f3c2c91bcd5486411850aaa3f209c4098cd6aa3b14ec91a4857906a215aa8dc5330676506aa8cc4dd0a6a46629e7c3c5279d545e016803109c552260749488aa2b0b143284b01858e0b2c5805513858a50baa88c4bd231d543e1e29186aa1b0b748b7550b8e2a1f6e3ed83c8aa1314cc380550785ba1c6c8cd94d0aa0b06f41bb51db878a476c66b518fa31e1a92a81cecb0f5a0bac330865d1d114f5626c93d4aa034164324909ea9ff1a3c37646638d1e198aa7ec21105ba1a2417b54fb858a0dcaa7cc1e5115553de038801f29d93e7e8808f9f0aca4422a7ad4e7064553ce29d9408a923524480654f1894e12a4a4254ef80b202a42678428a9c70cc4a71832503460602a76c325064e01cca7354eb80e2) (ReplayFast.packedGroup 6 0x944c881bf05de283429c88bf0a6a22e229cc681141a1a9443687d70d3e00940528057037a07641bb8301045e3d5a0dfc69f004a01540108015037e14ac07c91570a7213fc86c4539912251ec45941bf8d02283435288630f720bbc29986730a42048447f8191037e06ec29c871912b20cf44bc4719804a0bbc33985330a42048447f8191141a06f40df81bb0a721a7c05380a5060222447fb836311420cf445b4539941a19cc29986810d4a218c3b887b9111a1e944a185390a76237c49c8ff7125e24f445386cb05be25e4921833f1d2a135c07180ed0e8a077c42d859d0e31256647b8ff712dd24e64ae869b12b123fe34086a510da1f5c7d4488d9cce223245bc05900aa3adc2789086914f1a94431881123a222dc16e893c8d3b26241a2894285df009434e82ef0dce02940ec869f015201542af8301103f4414761469d85de00944538881068a2272177c69f004a0bbc180869d1f5e22e234ec2ef0d020384a5f894285df1a7401280a503b21a7c50680a906020bbc4cb855f11ae06f47bd42ef8d02283434f80250d4a21ac41a88610f5e0c0405281d90cea016434d82ef114e234444e881f2b960b7437a86f9112222dc07088ff11420cf4af190930b6e421a47fc52b29c50bbe34d86810d3e1a9443087af10c61e941808675004200544ea80e101e2207c8e486f905de24bc09b833106490bbe16e810105de08ac17d469d804a02940ec8a0d0d3e1a0405485590d3a1a6c180881f80b2015c02a8ccf1d8642948078f7b09de046c468889d0b6a3dd234ec99711ae1a940de918c89ef10c430644ed83ca267a10bc05700aa40e417a8eee82071ee44bc4025842e13b45068025020627444f5869f0d3a16ac1b786810d4a135c431886110d65494408911b103620d440f91d1230e475ca2d84f30ace15a407583a7031e126427b41038d3e0dbc34089f513b6135c34e941912ba16ac1fe94090d4a52e4431886110d6204440d883523a2461c27a84f30ace03ac1d38103091613de06181c124160f9a10bc4ed004a19a450680a9014a1c2c10b85590df213dc47f89630d0219cc49c896d888237fa49cc6a510d620d400a808b0ace15a449c82dd116e25b425e88ec92c7144caf648ff8dc21c2c10b86f9141a1a0401286a510d620d42768569036a0e7c310947089ef19a419a870b0a561b9437a86810d4a21ac41a88630f4a19c433a867309ee3a3447f897b0c4611744b1497b814e008c4a4c2570c2923fe30b8d4889ef14ac19a80150a3631ec4bd91c901c2061423586210119085e3408025141a1a9443187b90e1613b4334867309ee085c47f852b2b0e1484af681210bfe1c0c19d897912f523fe10b86810d4a218c40888ff1d42250a47fc2dd1a3622da10bc6810d4a218c412801513020ccc19a8089042e250c4a4892f11be23ee091927e842f079434086a510d620d42b4856701860294010911f10c2206c1b782dd26ce22dc02282170676063c4b688fb11ee137427a919905ea23fa4b6c05700aa05340a9896c842f1a0434d86a510c21ebc435883510c628042b380c3042d2606340869b0d4a21ac41a88610f5e218c752833b0dee159c2b480c31402085c41287b90ce2250c497910f20f210c411f8614842f1b2440d87af104a1ee43d282dd05ee0be410c89f113021374887927f2392490c83c84f303c60eb42488045053a085a500c949235a2802752c70b0d021a9443588350d3e15a40da8a2186060e7247fc0571e1a018c0a6928689ef1c2c27680250d02283419683591da61c0c1ac832d0e161a9443588350ad206d41cf824f1f5513b6506802509da23fc27b497581d6271a447cfbd0a3d223644688cd1fee223a47fc5330d021a9443187a5102223fc4ba8a211d4a3a8644e88df1d425742752cd1b138d28864a188b911ee277e16e95d092eb1a0433a80a50042050c63d897505be277c45c95d111ed277e29a8a21129123fe34086a510c61ee43858533066a23fc4ef89430a6a25224efc5330e161a0435288630f720cd447f8a211172277c92889c2944314d408088be92eb25bc29a897491ff1a6c33486730a563fdcac385210dca04842ff8703067623fc4bc88a1020224ba4bcc2df061d23fe4f8894312de178479344f7941a009434084f713ea23fc4bc82df2bea443445b48ff941a13dc5038533004a1a043398ff711ee57ac16e88ff116d13de5108a0c89db283427684f7144314ec5104c6da232218c408940713b516b63658f3e89ef0094276894313ea281c29986810ce60b7435291a310c60d2c3d289791fee23dc47f89c689db0094340869b09da250c4f882dd287a179c9e482fa89db1a6c012868109da256416e911910c621843d287af21c60bea276ca0d0a6a0094299868109da1a9443087af09ee0b7410c82fa89ef1a043528861103613dc1f0886310221e9402b8055129224dc75090e31d4e015c02a8c6d0cce16b475584250846464c7528939897a24e2871c22b05d53a8633982df125e3fdc46f90e3127913b634d805900ae015426b84ed288a3a82873c2e105ed40a626b84f29b6716dc8144025804a275e4ad89f313ae0154010801511a603dc27f810101d23762478c0bb038248cc0314465941a57bc05480a50abe275c010801511a603dc27f80e91cd900963398a0d014a009401080150ada1a5c47895f30d5e)) (q (ReplayFast.packedGroup 6 0x520a92ac05324aa0f52919c201163d07260319233039151ae1008b14a8b319fc2fd52dfa5be22faa24c1d10b25511623383d6a88311c46cc543d817e1f0aa19c61917ed2b660748ad8a857265461f5427946e03ac54354198db619b405195c70ab12a86aa48aa1154d502e31093f98b46183a2dcc6930b714fd68088ec505ea424292bd2572b2d4f260d2819f28d54f062d1862f0c1d4d5619e911106e608fca39534b8d9644e24ddc3730c4a26ea943d58321c94866312864ea41718bc2e951df856e04928ebc6c90e350436257810ca38318bca4251a3888224aa8ccc4af094e32c2873c1ab2b65400634d862f0ba93f0e10c90e69f673ecc117822b1f853ece7d982352001455e05e82950139443e36f86e10305443601880290046006c19894f4a20b52149bc8c50a1f714dca2d478b818e06343c550f78a4e14bc0a150e38dbe1b8c14650db875210d4866d3f907914326025808ca02f52741944fb78c42093c19383230cf2036c63386129df3405c77c8fb6a12701cc15a923ca02f054c7db4d2582a605346924b8d97ae2e341a58b469fef1a4c10c95e29fcf127c1fc47b7a2220cf43db4efd9dfa3f54831822920213bf677e8237045a3fe277ecfbb04623e9a6a5c70b2b9e1c02697cd2f02a205346a54d2f9a5e054c77e4deb9bd633fa6efcddf19e537ae6fe814f1bd5377e6ef814f1be13ede6a3814d1a553be60a88ef89eeb17ac7ba4faf84022bea7bac5e518813c9e30d90d0925324a40584f0d8076018a77dc11b1d813bbe01b807a820f032c0834eab83de3552752c0cb024d3a8619a81829d2b4f0412b4e8b894e146c9784e6f83520c7c0944e698a0a398625392f09c97063408d88f09bab39bc2788e609b934f048ca4db38d3e17ea667c6fb257931ee151874098db104c1f94c59806e018a515c61b161528a605684cc861f0b841874a2783560502506c1af0225281e03580691a4d0ece018802f0765280e08b8cf89403401c17a908693eb0cdc310959093e307c4158920e81b3240c11280d91f6d27ae25283b707f5276e24d848f0acd275e293854b0a41274615c8224939303a48e049a7894e11224cbc61f22f5232619d884f119126565d6834b16ed2646223851e93130cb4193839f033e48f24c0c0532b4d25ee23184ce92df20e44428fe70acd258eac4959c92bb0154a7680d5006525662838f0892a716dc2d890a69287185c30649398c3e44ba497c19f00e248620bac17702e9242631182d89207478c11148ff807203240a680bb024e570c03148c587f600c411148bf89220eb41f248b78192062c09348a784ae07e4306489181aa319a3f5c38906fa1b922b6c19b2695078e24e846301160074224410382061f3a052c8110fd500964f581e3004a254c05288910ada1c1c63b914f0a661c042b681e500b2015c453810109e222aca2c9024914f015c02a8ea726fe5122448c953112204044654891814a01541818ec0814b254c0f184ff1196040438380250ada14cc380833b141a14d434a82dd05f21ec43d287b91022501c6e689c9138e0094383856d0a661bf438080a512062244a1594d703b2503a448c52b0676029c052830912f20d8c09083350a4617fc8bd488da7ea472234ec33b2a11119607b90d8842f168c77141e383c6085c34f84fe842f373410b88b9042e443410b89f313ea0094506805703ca267c34e84651c3251042d04465842e27d40f189f30ada281c23286c70d76223234ec94305ba262434e9546911b250c16e80a505fa223487d81d50a5645ec30b916e911b046ca134465842e27cc0f1805700aa37246e786bb2bc9085e6e6821703c60094506805900ae0154232869505ba0404446856d0a76276c26b80e9280e373c62c8dd51b92203c35d86670b3616d42ec8a28911b085c2328101015202942af8a0d00aa57bc1818ec288cb119450695eb0ad90e563468efb0ddd085e1ca8a0c83c702a4052855f141a37340f18216872b234cafa856c842f015472095f5216d078e6e680a9014a157c506805900ae01541ca86c7111a1a0c7c788612236224429d86ef21ee40e47778e6d042e0a8c2778db3018e066408c810503c64d52448c88d072a3e3c43188110d06373405480a50abe01544488a07138622e486c80e903aa4324273814b09aa2562448c1e500b2015c02a90f720723bbc7368b8f110236cc24c83e9018e066408c87e722e6041a446c3951b9a02a4052855f00aa22344e188b901d2376486c80a500ae22e40ec80e90702392c4628e22911b283402a853b0ada3bbc736811911a50e566e6802513ea029402a88d721b207641ca888d18da28aa446c1e5134e27d4506856d0d7a57ac2f891de8a7304dc33d832485df082c16b9200837f19d433981371fee0cc47344025837e00942b689d6804b00940df82ef141a029c052805900ae14e44f986970d320dacaf589f113ea0d14446908d219a405c35885b321b5223634b8025141a029401080150d6603dc0ec89d52be914e629c81bf141a57bc012869b144e19cc17f895b141a14d45018533014e029402c805700aa223475d900705ea22dc1b18ff71212455c7b9488d80ae015427882191d3914e601281bf0a720bba38cd0a30b66403229cca0d0a761a5c4ae80a500aa0764afa81bd02023a043598e8a85df28344ca856d0d2e265c29d8988837f) (q (ReplayFast.packedGroup 6 0x15940618745013a1d043f287c7100a1014260934d1a0a58ac68596350b5616cc31e8d090dce108c67e8e630c1208641a9563587ce08cc1d38d09084633f2b15c1091a0610148188cf310fa33ac0d08cef0186122c0d38ced00d206240d68cfb05461d1439787e5256216dc031800707cd4d368188cf31a0a08cc67c92a7a69a342268fc3ff20b921f60848d03091640c4679818910fa33bc0618d1f09e2341c0d881ab19f633b498582a305ea01a408d92149a3f0424681887d19de000e061848b000521f60848d03091640c4679819f034a068c6768d0719f602fc278887c821340c467981090c5733ec67c937f29310426b158d09206233cc0c480ad01560a8c0848ceb034e06bc0d08ced1a0e33bc03480bb0c5658e467b92a71a3e1decb1a4d1f83124edc3a08d010936125c6858cff08360edc68f5639a06258de1178cf2ac6b071c2b1963189a24a062128d048c5740c4679962b1a1231249588d051a1633e4a4c8425145202b426880ab28f23eac3118896821358ac68480ad0212341408d8425257633ba084d03119e60bd40c480ad015631243159281021233b40d5822f1a0e08ac67b84f119f233c416994791a0a33fc13e8419143118ae8188cf305ea0a8c0c480ad01561d6c8b983a10e3a08ac1178cf119ee33e416982d7228a09b41b78cef19ea0d4405d806b03c23794373862b0b56450c685562ba06208cc67956099bda33f295bc5a30c121752892c4191fcd40c6055920f03d2449495890311a154496055920f03d233c411a8cf705ae33e411a8cf707220dfc8928ceea06333c411c82351a1240c467b52b19a0a4ac4b188ceea56302ac08d8ceb256258ac67952b1815a58d49588d09023633ac67c86bb2c6e33fc05d8189035a33ec15381a719da01a43a287e5256e14041fe84232c120f9ab1bc41d0a014ade2d585b7256e33fab18d2b11a1258c467c5635ac6a3412958c0ab046633cc958962b19d558d624c848f092a33fc6818d012c6710648b652b1823633bc67c92b11a090fa627883e8a5634ac4b188d0886a70d4c67a5631815a02ac8a28cf70c92340c21292baa56302ac323914519ed44969588d09017633ec0c480ad015631248f5920f13e2089467c8cf1003600c40fa81f319ea16ac2e585c90b8a08d433e8cff1a1633dc24c961910421cbc67e8f0d07fa101468182d728f20f441c982d3224a1342818c0ab0b8a3eac16b8227066640c2b17c26d05a54ac6958823903d233c2b16c4a71a0d58ae907802d022158a69278cf0ac4f12241d48434a81b002408253bf8b56503468182b119ea0aac67b82b91a160a4c9df88470c5a02bc05586e70dd2341c2af960b8aee3412a06c2ab19ee0ae4b05400d83320bd4005874524621e1c006821a80170024005940c9e5b086c3ac8f2cac4b191468456238236583ab10c4f12c1d587e11d8d08ac3b16ac31e561b831e0a643a0561980d60a7c3a24297852e0a7467b92cf19e9585e25186fb0aee157ab0ad2a7038d584e9758cec83e307c40f4832f206158461bf8cf8ac1f043c675560d872233e2b05c6491a1558261d38cfcac0f192468156058c8e3422b01c23519e158060c48112abff40bc4bc55fd84f64c922ddc5c10b7553ee20b8d1e9df353ec95c94d09b97100c20290e4976f3be46e54b8d971a2edc19e8b82abf72e045ea833d17692e2eafd8b4506962e2aafdc34506862cd2afccb8d068a0d0c59b4a6b94a229ac53a4a5194a2298a5c2cb49170957de88a8b8097132d0c1a58b88a2ff0cbc8bf4ab18d9645ba523ca43152128b651680e501d22ac2516ca4701d628b2894c52b22514e56298847a9ca34e547284e63abee398c2288d02abef11542268d00a5ef0e9c97b4d67895a359c2e8803107f557d627f8ccaabe7006c045528381664a0a9b9c67f26e54f7e9ef872ca88b01341d89444abe312b41fd400f801e0f92af7d5ed1faa08ac80855ed846608e47d3517fa2fe06a419155eb947e03a456b4a5194a2294aacec2391e9708cc7a5542583fa02da599c343068a2cca713d4252b3a08bc7134fb381b605027d2cfa51f652ca61a28b2891b306f446c8568abcb0f54018952eaba3006c01883d4a5170144945534b86864d2a3bcc0790ef1572e25e856eab8701d40398071064e0cac371867b0a4956d6075916ea34f44548d39110ab6714bc990401f8bd6007aacec2330476385a9eec61711b9431686291d0a727188446e51358c4644d29bbc07500e64f72779c6750cf2174a6f7c61b272537ae9bb86109bbb046471b401f803e287a4b9c9731bb934fe69f8ef302a237ba00fc01f2b3a0bf200fc01f013e028c05089292b3a177c0508deaab3b160c00f809f014602842ef8929002e01cc01480712a920d646a686750b420dfc6a182051f4b08cc11d82391f4937ae16b89628a1713742854d4182a23502698cd311bd5565e050809f00ba0d8aac4c76d0fee10daac1c14f03855526039807125b51f2603980710f914b6e196832690f721ec96d8ed8a4171a6c2d1920aaa8f00c401782e6944f00bc26f8dff144e147aa92c32f04de0ab419481a9016104fe197813f049653d209fc033027e53b2a84c24f065e53be045828ea97f52fc67054e388761832a5fc40519b952e633786dd005201cc00b806f2b6a3b8402e549d8a36457aa39c0bf017a32f2a38c6892796) (ReplayFast.packedGroup 6 0x33dc05e923d19d60adc67d8199277d1c760958ced06a633fc282851b1d9e34022b6c4a7293911fe0108027001202fc05884a11a05002e016800b19e6484467d800b19e64c2c67b80bd247a33ac0cd802d04464efc907400ba47a33ac00582f50e3a33ea005c22f19ee0d4c67f847f1a1616dc2b6923d19d6066c278809b018a21f400592308e3b08bc67b835319fe11fc68585b70ada14cc0048cf906fe0daca4283048adb0d4c67f923d19d6031415482ad19ea33ec17a87590ad9173e0068cfb251e33e223fc22f19ee48f4675819b06a633fc278812b19da026c0628009055e497c1d0923108fe0bd46778cfb070a0d8c09981d288ff08bc67b82af24be48f4675819b06a633fc278809b018a485c9188a0305ea1f0c67d43a180d601b41d08cf4825704ac2e78d0b0042009c00482af24be02c42e78d0b247a33ac0c9806906a633fc04d8487095212bc251874b1a02341c68187e9075a13c420283e487431824680412b99ee04ac05e85cf1a1648f4675819300d2026c010802700120e843a187f110fe02c21d0c021004e002424380b0825702f42e78d0b08fe33cc91e8ceb03260d4c67f80c5001202bc15d82b519f633d417a830b0ed60e8409584970a0a341c31b85608b9f11fc679923d19d621ec2e78cf7017a1c7417a8785a67e33ea2e7c87b015e0d4c67f847f19e648f46758193018a002415482ad19ea33ec0f0830b05ea38c4743871d1a0e34143c280bf240a340c2e7812a90f70d4c67f847f19e616dc91e8ceb018a00840138009250a02fc05e887d0162340c67b82f50942127467d8cf91a0e34041bf933d10f54a1623f8cf3293248f4675847f19e61c7467c82f519f60d4c67f84990326026c0348749108e16dc004837f250a0daa779d2bf1a011c761a98cff093248f46758193013601a43a587e90e921c7423f8cf30b6e031490a8cd58436004403083e690fb0d4c67f923d19d603140108027001202fc0588d03094212746838cd51a0111fe23f862b805a088a23fc02d242233ec3158d090b8a16fc43e43a186a633fc91e8ceb00d2064c062809b246234142788d070e920e843a19205270a0c2c991814b08fe0dbc9818cee90fb0d4c67f8d0b093248f4675819300d2026c062802f005a4c2c67b80bd241e27c43a180af19ea4814185812b0a0a3952315d23d06a604842ef862b0572087a315d5c51de6174c33b80de86a721f491e8ceb0042009c1a98cf305ea33ec315819b031a341c67784ab1daa5262315d23d19d621f41a98cf319f20bd467d862b254e16ac04d802f00320084013800918924cfc1178cf710ce0dfc681836b06c602fc373869b29ce08cc68485bd0b8619f468580dd19da01a4aee533f855a52621a9d2a7005a17442e5925b06a518ae24392a710fa48f46758027001218ac684823b046633dc9668cf28c57172c67982f50c554ac691e8ceb0042009c00492b0a54f00bc95383faa5634de467d92cd05ea33ca953c02f005a02bc1108cf3267e0fda43ec02f10fa127c2568d031a16341495383f7083a5892953c87d093e340c68284ad1a160fc467c8645254d21f60179177267e33cc43e8cf71a0a1074b0f487d805a002495882ab10f94cfe119933b9cf23422958d23d19d6026c017933b05560ab41548cf319f633d40cc806b25621d1405f8d0322ee106468247598eb2379299dc021004e0024058487d90fa4cfc685530b8556087a958c787267637923b5c76b07424a740f082f504820b1499152858dce18b243fc487095a12bc2548cff1a0e3404283887ea4bf00840138009017e02c42518d02a47b0024089409b852600b4907809a9db308ac678409b8012009c149809b004202c204dccf3054633ec1498009247a0db41528d0b095234042568cff075a12bc683829d19ea0a8c67d809b018a0c2418f8ced0a0e562476c523d854a18d46854297854a342c00484a3052d40c637b94d89e5b1bf4338860c9cf310746824e31854a13c42db8f2c90fb123c24c84951a0633fc680807510cd1f1e67a806b0e561d043e2ccfb033233ac0ca96128f870aec94743e9855e48f21d2c3a5033a33ec1eed61126f90e9624c82a100d60fa41ee85b707490f7603582a1093202fc3a587e9080a00241ee43e9817e1d2c3f48405001216ac1eec3e9022633aa121c2a104850d462d58351074b39dc67943518b56122c05f80090b6e342c25782af22864d8c3738cfb06a24b3c0588cf500e207841d28cec86a30a8c02a8ceb03320bd467c8e79124a33bc1b7811b06a21f143e38757281a02721a9ccf71a12191c68541098e3a3792004c0090212340c1a98cff015a102cb048d048013042468180bf06a633fc8188cf30012123c24684891a16341c68081af036206ac0d283b719d633ec6768cef05ea046c942823322e6342439894fb0f8633f2004d30b19de042468180bf206233cc43e80690002002467681a7035233ac67d811b1c620f7243ed03119e621f41a98cff2562342c2e18cf91a0a107492f52b18212340c05f835319fe40c46798189015a4ac415287450e5e1f0c67e83af26ad4c2e0848d03017e40c467981890342067c0d18ceb19da4c2c67d806905460bd490a822f19f24ac467b8e791a1521f61198d0886a70424681903119e6062405680ab091621f467581ad034e06bc0d08cfb19da341c67782a300d2)))) (q (q (ReplayFast.packedGroup 6 0x34240eb809b19e6172c73b409b8136340c67b81d700b200241098109091e12246858d01055e01d40584109842633e467b81d700b200240848d0b055e4b94058889f06fe5522084ccf706a2042467a829d0136340c05f821b00d61d143c38de50e924a743a587cb03c2077c156862d048a0d2c67d421b99f233dc9bf87c48427042467a81e1053a026c68180bf19ee075c0578487095612b46838d0b03be58040cd8cea83bf01ac3a4929d0435042611583a0813733dc00485cf1a12075c24f81df19e6026c20d84d1021255f448482d9045633c413c8cf927120bfa0efc2ab0b96285a04dc5cf1a12075c24f841b1892090404d8d0b001201649678cf505420424abe844b06a2078416982ad08fe33ec230846f1a0233f424a83a9086a1fcc3fa8787253a211c6f28245069618b20ebc3510b9e342467f81df0426026c68581d72502133408482970896126423f846108de340467e8403086a4b441f34297875a0e9c680824319f90906266810909a2085631189b683af18ac2e78d090426077c67f82151a02090c67e840319fe173c68481df04260854680824319fa0e9c04d8d0b09320d441f387e507ba090416b8cfb19de0aa405d81d68487108439e42418b9e084c68481df189208ac16c8cf104fa09e489f9630842b33fc2e782130136342c24c81df06a20eb410a80bb19de09041f387e3244e0b5c16c82a904b233d40f0824284830ff426885891a09085603685cf0426026c68582a519fe12641ee82d705b20aa412c87c519ea1d240f092f28427077c67f83510012340c1098d01042a33d403992cf259a33cc120805519d60a5c76d82a307490a5e0c6819907e9085667f83511a06084c68082970e2e33cc14e82151db65804675471783be002402b82ab12510a5e1098d0119fe340c14b862ba4c633ca14bc351257e1f8c91381e1053a3b6c9728d0b0f8a090c15692a2842733fc681848b017e077c005800900ea4b346798213048233d416b92e5055a342c67d87c52c321e1c74382f52c1d09060048925259d084e0ef800900ea4b346798cff06a2084c68582af0162015467582150c1233d210ac48b017e33e41bf8cfb0f8a0bd4b0c87871bc9084e2458405017e0d440058009054a08ac6788cf907220dfc6778cfb031e0d4c67a87c72c321f941f380072c46018a0efccff015e077c16b92c9090e0d442e7821319e6583467780bb052e340c10a8d0b095e12a41208d071a021f9403693b3074b584467d4215854a08ac6788cf904da0dfc67a87c5074a3b6c10a4297ac1a33bc05d8487015e02a4051800b0012026c973849d052e342c6838d01032201b43a287e52c424ee2120c09b09523bcc6814213a5921b8c36f81f193e2493c14741df815e0b4c24380af0016002412c862b0dc20b5c138827d19ea33c403581df045633cc67c914506fe33bc0c38cfb0176063c14f874924b64a740f88241042518ae05782d708ff31249508cf887eb11fc67d43518b9e34241a892e51a1618ac67985b719fe16ac1fa43518c5633cc2d585cf1a120d447d58d0b0b6e33fc1fac5f70b9e4cea1a8c5cf1a121c5c1a88e7919fd0d462e7862b19e60b341fa8d0304b2122c1a8871d19ea09b476c471d9a0e02fc035829d03c2584467d819d24711c5e2e785ab0bee34221fac5ab1a12002404d8d0b0b6e33fc24f8867083600ac1fa462b8b5639da2e7c233047258a4679447f870a33ba1d0ccf719e20d4e154962e843f0a6c3a2421b85a609641214215ac5a3402109c14119d9083e24583ff2669075e67a818f2c31026e04d8cf71a12128c00496370572171450b412b875e53ea085c62305a5026e1578d09189233e4a3c82d30c42026c6824109899a14b4268409b8946109450c401183224eda006d1eb2c05002e624835319fe04ac67680db01ba002c24c84970922122c6858d071a02340c302867d0dea582c2ae400b8042009c004800b1a0e003400891671a150046006800b1a0e18ac67b8011247a33ac10f8cf308fe026c1a98cff0b6e173a006c011043e33cc1a98cff247a33ac04d810903ae342c2db800d0f0904260578011043e33cc0058d0706a633fc91e8ceb018a024c05f80bd1a0633dc95882af0552042c6858cf50eb616dc08441d78022087c679923d19d6026c06282bb056a33ec67a819905ea4b82008c21f19e6002c683835319fe00246828011017e02f423f8d0319ee02bc2bb92b1055e0aa42ac8d0b19ea16dc6f294670e39004691e8ceb1a0a087c679800b1a0e04ac6768021004e00440c6819919de33ec2bd81d7045e33dc9d383852b15075e2bd80af25fa457c1ad813503ad004610f8cf3042a33ec99f8759043e33cc0088cf9042a33ec0958ced013600243a19227042608bc67b837f25b20d8c67a8309272249ea008c21519f6002c683820f0022342c1d084af0df6587410d421586a633fc91e8ceb043e33cc04d80c505ea004468583a10e86485410d83e3043e33cc062821500b61c5a10dd23d19d6026c06292150e8a1e1c3f2821f19e60d4c66a8cfe8023083c10f8cf30016341c0958ced06a633fc04d80210b6e1d643a287e50f0e086c00892ef07ce101468147598016341c0108027001201b468084a70161083e1078cf70c57087cb1b420f843e33cc1a98cff01360abc1548d0b19ea16dc035820f1bc9087e10f862b0556) (q (ReplayFast.packedGroup 6 0x14cc22e4fad8e1238842c98fad0b1d4ed623b8d98a7670e942548ee2a757012c1054e7f857a5092739ce730316064c73f4e73a8c239ca9d3c6210b520934307474b865e093c974432b8e960caa6a7cd1f1a9e0d02401c07310054b1e03492c6a74717dc2fa841d229d3ece0d4831d1f6509067d584a304824b929c8c0ad09a14e2ea558c3e97c314dc29a8be0928f251c3505385865a0c8a867c6c7219d4dfe860895320214de62d384470c2941ee881864720f54dbe05184450a4614949b586770c294d7e37f810d0e014d5e1b2908aa68b4d140be534d85b2417a9a2d3ff02914bb602992ec9ad701ac0338d6aa68719d433c85d4a67f120418d847a8823300430e8b22814b461c0528410a67b12c4ae6533b89524bc299bc61910e54cd622080bc820704840814cff99fe0dd27fbc33d26863fda997c1ab028946a68d48fd8a64f1a24a495323897a195a5c9cb2917254c5e3178cb08d3b20e43e781bd237e1a742b4410382060dd2985c4a908914c0e0d18a02a5ef0aec1b44a478c32300a521ca43148e039456d52f38c322e627cdd55929252cb655b80eb16592b66029932e8e7b1cf40758a88951f508c4754a419482039456c4a41951e03ac5204f6d86861b1c4399223245a1974ad84f678d963d62701c0e50e9219948b74df59c0608ec6fa4e8f9c0604647474ac195823d9c3238f9a958319343228f6c94cf0a1c1138fa49463299c56080e91461299e07580e514cd413e8278772a5c32e7c4ba8ac4a5af20ec8e442a38c1619f214fc2a3053e3fd283ec14d20f94b4660d947b15e92e2e5c595faa59b137429f84f28ddf0d2c37752b186962122777c18b1ddd4a9e30d95149db7168c76d48ff831623fa951c1b12c2d4a7634694a0944f10f45134fb7865e3eda8abc06b22ad00160ca8004a51f08bc9da5285892250e2940c44d2c4d3fc63888ff0842b14b410a4d1f8916347a937c06f259940062d1900098b302cc62c525f813e50624bdc49d12f522de0a688b6a47b00ac91e4cef8e1233ba503c067140d05260d38148a47f0d7cae94de78c36379a86fc69921bd392630d8e48a47b005ca7b43f3a2da0fcc24047a18c1a184c25687a0a397081c10581eb21c511fe28d847ea1c3013c8e54eef816a560a083c193020d0e1e12e8eee86f70dec1c386e49ef3372c7bc90e0a4733ad48505231856e089290ac4b108624e528e2c2cb11b144be311912ea34b167ca85518d857a0912676c70b19d9459e311832128ca539a893c101224d457e8c69118885f10bc9a2842ca2b317c444d51459f321aec7bb513f834a49ba893c34b05c20e52327c6190c9d43e60de8568a1e31a341a19277283a46d2820c7110a5e0cd491f8434a07b14b499050358246548280dc52f23493fc629794489f6b188c79d4fb18c361c6a79cc33d061e053479c4fad89460a727bcc40b21e13d2e02995e49df73bcc05885551a953bce2a98635263101e603c912704d53b6e3178cb10c2a18844d04ed98c26183415a863c9d9f01ac91c4e9b8b12132a743c05107a939e6aa383ba9c630b2c3e792769bcb0864685c10105f51f4e08087d29a130d643178c509a0f3d5c08d8e9c9a0b3fd418590029a070b2c8314d018d6a1b92676cced0e0133fe8de82f699fb1a24351485186b233b4a6b483d897a55ea2dcc851107a16e267dc3a10cee25b267cc9471f1d33de1a186ee99eb10942694cf3831a070a47fc11d11fd2b1e07280e9158d33c62e289d099df1a6c2a786390df933b6385839d0736043437f41478282051c0d5851e99d701449f083d499ab02e401b8e9b257d31261dd9176977b006c9934a6b856e4e2a532c05126dd2946af580eb01ca2a3250bc04d26dd27ee38889fa94074cdc3804925a28224942134929867a0d2c5de4925893a112243fc49326bd21f605684ce90f7060c024818090cf013c0258184908f1884a1847f58092022a3e9c0e5023e55144e347cb8a9a44a23e3c61f28a1085633482148e3f4bdc24c871e8f8b0c7c28c47c38c42093c197828e8c9f12f432747878c32408a3c2c785208208ac7f94785846608e47da476b8ed608e47a587850aca3eb23c2c2331f611dae3b58f551fe215947f5476b8ed608ac7af856520791dae11590348eb70cdc0c046518fa619423acc619279d1d2e87c83228e93039c8e2473d81d20394569473b80ea129c9d3471d8da61b841cd471789924562315cebf023238fa2e7c61917f515b6196839c88ff06acaa044618356447a21ac711066a406a1fac62309990f7e77d8f7884cb099498b82ea87bb06c42af43a58c42093c30943a188824e0a1a8c6232b350ac6246819d0e810a7615d93aa852f03d4a1b421f8182087a13cca5114d60d141a58a64848b0cd41cf4243891a02e42278507024e1db490687f70e7610cc003807c843b06a4adf421b81860f7a109c04d2b4d078631e84a90c25077e13793a283af10ec05ec61f1961026e23393c4801b15ec2b6400b8aee452a004c09b2c6e026c00682b91a16581c00682b91a16026cb02800925ae33fa004c0090136397cb014009801a0ae468582b119ea01ac15b8cfb052602bc04d821d001634041218cfd074e0022005cd0b19ea01ac1d680098b56126405e800b001208d467892ff19fa100c1f387e5021e1d140cc8cea801b003404d4109889610d204dccf70b9e) (ReplayFast.packedGroup 6 0x54fa912c01529cd484e00a94ec92af00544ab520b802a4b3a8e6c015262945fe00a93989dab005476a4e2b802a38aa797c0151e5d44ce00a936aa25b00549775121802a4b9a058c01501613fb600a9120806700540194e0597ba2eec7028fed13e6237c5f28acd1b4a06ec89687730e36056c51580770e960af48ee8b4ca25b204c8e88bde9f933f24a034fed9c0a3aec383867f13e636947f686170c3228ac79d852d17b53fb646f871b2336271c5a64e059d76267c33f89f30e0e24e446f8be517b6186443a87fb106a213c702499f9d7627cc19895910c2e267a7dfc7651dc531ce30c8c729dbf49e488981b526793b0600a87092ad93aee5f494a914f53ae6075888c9d6745b42ee4dd59baa376a737c4bd0c324b1270bc1290a45381616593b69b9b188c8be4597802a021c9208e7d0b2e24bc0c24d1b86e608fc15e8916999f188ca184ccd8f6246ba505c337010e165c0c28431299527ce5ee89f31721280619a8531132d27ce53d93ef17bd27563d282c926b1270e30f9316937f0cec6f749af8c46021c14749a9802a4f624d2d20b2002450476d499f94f6237ca9e8b4c933b17dc8c549918c6a52124adc5a30c5e18524a7c69b0c5e537498b46f3865e1bca29cc3310a723a3249ed5ab059d24de49b831f12d924de30f8441074218442d1936291af3b9c8d1867711ad23de257855e91db0cc4a1448df91be2f72474cc510c020c9a46fc66117be522453d48d78a5211041d08e6f0a45234e00a93bf132200ca468c5270a9619dc338851f0c0a223a465c6010e0522e633e8765802a1d92455c62f042d223e2a592f88ca30b2c32848578a524ca2418c35f0c6e1bfa2dcc70b0d3651d2276d4d70ce6149c44743df8c5e278a179c5b90c9d079642b864e815314a4220861f1dce148c89984e10281029e2a587090b2501668e6856e80af17dc63b40558d9244b2012c19f02ba074a011c4f11a9d008600a86210e96093c1d286110cf245fc1f4401591960054011802101ee015c012941300aa436445c81d11a360bca02bc0a703ca016402b80550042005450086bb11562674276893701ee03a408095e6814f20c405383df0049029e02c80230e1e1b0434c80a7229e02a431e805711ae23444a792129063079402c8a01106222aa45cc02300aa39041c890d89167428c80685b72175119638883352449016602c89a5116601647df81e5004614044cf911910c6204450588e908ca0744012446580aa008400a846491670164a7c48ad88ba193c450c5330c4a4c6244ecfed045640e23b0d1731dbd199e347834b23d9198e10c85e50cc515b6310860e80b3016401242f380ae0bcc11582351c2d016602c856d11be008c0e88303113a37344ea456d80b2256ca3d893c89d31b2435142f380ae38141178e0685df525470b40ff849e5074078c6790749016618180a700ae0154179856d01fe01644f981011d3a08bc11582331d623a4476282d304f6109421187171a223afc75c8455137d01661fe805700aa445402c80f1020208cc74e40ff804200542bd943a81e34454431881107fa008c053805700aa01640808e9d1d8a08bc115842508463ac474887891d7e3ae4169827b0e2e344422a88ec80b321ac3b088631022158c02c80551386199c27480ff01e23aec17a82ee81ff03fc7618191023d13a6011805501c2039ca1b81d111ed03c62b1802300aa008400a84e91c8603c440f42ef804650841778385282d199e02c805700aa3a74803900f01fe0464274c49709d115b602b805511a622e488a88630ada199c4a794648ccf2044a1288d70d8e22e445984d70046199c3c48d1b09cd199e264940d115915b617988d30bd6008c38885330af6199ca1288d728fe3cd419d856d1141199e469805711a217d445e42f393520f7c88a886122361a2402c805700aa22e445984d7199a3b0480690a305e60bd4a1c894f09e2199c8da90b70b36333c46b49a991a60f7e011801500aa390401080f107bd20c67df81e5133e008c02c80550042005407b80252892390407481d1260a5142078c1d101e1008e011883124da514a476c9a9135e282c4764e339d6638ca7afd59d1eaa08ac7af483180ae029ca3c45458a0a1122274c8eb0a8a20c43f2905d07ca136c274549d85ba5222a4cc33d2b764442a3cd41305ae3e92993c2dd264d45be16e86c922dd519e19b80870c460a42049c09300c5461e38495288e4b1c948c35465abd23a72a30c191038551466e78e3b09e2390aa24c055286e53e2a1cd08d00ae0bd480642ef80b2015c02a82ee9d931a643604a0189f20092177ca011d91008e0538057002a008c177542580b2015c2d1862f257946963e386771dcd16762ce91a49d2b095419446f38c42093c81683270cde19e40d886e50de63b8a190c67d06423a52428c32d06b253ac42853d9ab9e33b2840c60d0c260ad474a4fc3941a4caca0d4d23867a3f0c9ec89cc92e7348c4b94aef95ca2b7c29f8aeea0a3191432690809a7f01c48284d239a7e054c0a68d2286db0d8c98c836c9f0706340cc8f829a67019c0368d32877b145c25383bc86570cac88f4d038bd6340aa11c1232aa150761978322a8331d543ee83c8a81b186479f521f8932487a9e7c7092bb54efe27084df00654ee685d864920c11c5e3118716a5334a6416b53b78c3212f43298625290a))) (q (ReplayFast.packedGroup 6 0x38ce753822f1c653a9e71181191d4d407680e840b206547e605a91f884bf3e9c6ad825f1fe957ae8128405206557a682d840320b11e5e3cb822f203a100c81255e7a46e1342af2c0ab03a9577e95a81d4a47300e401b8008a21702ec0e3507f8942164a77fcc2b186e14fc6224eb5a4723ad477f5051a0a2442c83f86492201577627890a8aba74da49d29484a2bb01448ae8e86ab9f45e426840a5878a0292adec6870d4541f6ade907d2391571655f91fba8f62d824edc34b20a9029e29380a68c9f12f430c864f2b96117432b89db053606448fd4cd791d6335c0708a0aab7f01cc037828eab770cf492351e989ba47a2901c51b0356480aad3ca81292a2a7aacecaa5097a2a0a57fc2c715fd2b1ea339019133d29b65f684bd182928ce5198ac714d94c0e11790569fc339f49778350836f12fc5fe4139a60606dc7f08bca804f009c09c555dab8655722a6c5270a99504e1ac94129a471a1469152cd8d1a4b321c3c0b3070d3ece33a8fb2a0371c4480d4a278a52289a699c0691a65459e0b980f4931355244c443198632459aacdc70d2b194d660379358a47f02ac91f49df8d12277a66ac44f19a9562e060961a8437064410d4243832e090aa84c6212a112576a75895c8f4f1b2c3d3413f8f9204fa99ed4eb26794c0e5658a3d037a2bb2953c3c52a1e335c6104fb38cf63ecc4eb49bb90da1f5c4348723059226ec953517f86c20d7c8bf507ba6063882828d05120f556260e8852f18ea033c7504a0b8782282aac1c6d30dae0a22abdc0cf01ed55b613d808ca687044c99581a1073940d626e853f2069484e2f08af09ef71284251836c9d031a1c3448b6a9a8f2ab452f834514e1008e7bd8f771a8e3dc47b980231d01439e33d8675024a4d0a77ac6890d0a2df26efd24329062cd26a0c13d1a82148c33d90e69a8304f42924139865e00bc00c933d2426091c09c80b0971b57e45c64d259bbe34946a08ef4aac303a4531555d86624894aae454d839e1532aa8c3f10ab153f6a7e8288a94f03ac27543678d3e0d9a7d9c54b1f663882a02d4a718714dae3d187af231104ee9b5813b1bfd11be23783ce9773271c5dc8117280955162a780b0aa7f57c49b686fcaa4b089ca92552d8d9237ba8cbc52f0e22465aa94d36b0a3d549611082ab0511548615582d2870702bc267437986f20e0aa8acdad0b2915362a6859497431b2c5d0550b93d611f297bc1a925ed53f6a3b828ca9f7149c37254f980320232a7bcc2923a2305aa7ad47b162953b69c58c30a9cf21ec0468ea0914f229c30854dd8cee147a9ffc33527fd536e3f29618a9b302ec41054d3857a52ea844d0891109533e1d794cca997046c75f45a58bae175425585a4a9770a249d5828c942f11ec50b8480a957127c62454a1a54a54ca95cc3cb08f501e630e8078a4ef490c95c9276a92b18648eb54878a92111428f463b895e02c231cc63b0c7202c24b7c53b23a220444b7463f8a7625bc31f87fa8c971b1c8c8463f8c9618fca6954538a762e3a5f5c61b203d2f9e19794ba967b0dfc05b478b860642e21b3cd7b169a2e4c820836700ae2cf443187a50f165324585478b80ae2cf443187a5169a0b7417581fd0d06524c6d2824f0f16267c9af478b9346093c3c58be7042e18c431992e7016204bc96d478b90c2446c4348723246a533c29984b111b61e24a298be28b2f14c42cb4643822e1e2a1b3cb93169a2eec1a288df17d60d14344836719fa190c3905479888e1832a3ac337010e14c40c1439582020e52a32c14d10a9514e29b8be4970f048c5c354518e220744122504197d22f745c88b93169a0d2c82088df17d541068ea80e914f52fae6f9863f19112e4e02b8bea970f21cc9168854969f074445290411fe1282e2988a0a967b1a849268689169d2ca63188633016124a65948b3d165224a45c34b2997260cf45948b4e9d673acc65847d383721f4aa24c4bd1d7d50ee19d94fca8730404762521989624862514ca291405509634d862f0e09508605681d2a6bf18645ed50ab825e4c5284bd1f10739363e385838526bd36366c78d899b1a113c2268d889b1b425c22a8d8c9b1f363c85584512131505e75882351d21504eacb92f8a81b56a488f85511c414f6618183a2a77f447c7504fad8a9e154475dc35b016138166c98d09806e02cc1a749afa906271c0fe80e1135d27ce34b8fad2909270e22089c2935f4904a439466933f0cdc4d748e985ae0a222c8d5471891015e5ee859113e6381475d84fd1a12015a2c8c9f31c0a0d6475d941b18a21a5c33f832d09da15444cf85910c5e23a402b857122f53aee75d8bdca7330d6438594d72a5a1bfa3a4c4d70e914dee00a86fe8b2316440a182e529b5338e2808ce2a6df0d64760c3030869200e7f888030aa24482276c54b09d9200e2978ec0802b00544014d3f802a34fa9b5c015277d214600a88509f5b00547d650e1802a43829afc01526bd4d8e00a936e8f4300543d05041802a410277dc0151df533b600a8ceca2cf00548b3473b802a1cea90dc0152435084e00a8212930300544c043e9802a0fa214ec01505394d6600a9524827f005409f4d4b802a352a882c0152209424e00a9092a67b0054a7a5315802a577a97cc0152b9d24be00a892e821b00540864989802a2622977c0152b4d4b9e00a937aa59f0054ab0526d802a) (q (ReplayFast.packedGroup 6 0x3cb40c89141093a254c8598a1b0c5a030c4d64e498df21e1c2f580791c921192728c187019e56a2724c3350d3e350c385862105224be472884a70c1a19ac7244e518c420cd434f870b263219a4724c17527b12c6e3c386f906b611942f580790a5618848be93e30cd23bea510c6732b0d1be6232869f0f0e17ac03c870b066a59bc37c85832c9e072c51046f98c421c2ca6886ff0e0619a4338869b2cb618342fa91411cc2129c26784291ca111963c385eb00f2119434f862f0c6e1be41818e488df31a7c31b870b05a65982232c4650f0e17ac03c870b0d3e1be41ad835916360c0c72a89a5257a17ea72ac69f1c9348c42fa82d31df92c6e1ac835d277e0234a7380192b511be619a870b2cc21bfc38192b5259219a42ac936f277e3954ad944658f0e557c1ad83592b2e119437c8efa88cb557c3c3870b26561a7c18185eb00f2119429583df263217d491886731faa40448608ec5217a147c91989eb214e254c2788bf91c922c6aaafc69f0f0e17ac03c870b2cc21bfc381869b0bea39dc1818a0d1faa4fd47d7446583a2152cae6956d05a21192a68c5832abd01e63c3807929a23a0435088630f4a59b46a48f66aabf0ccc38587030a9e154498a965ea9a30ccc385945386b2463e1278fb71da501e68c786590d122d5c55f8afb1f5e0b1c03c518f961e1a94a6888630f4a598a8c3c62f230d3d9e5629267173d1e1e2f587872abe291c7b3966f25a13d9e7b38bb48f0f569c34186c72cea1e1c8118bf70d0614eca298641231d59d6b248e88acdf02dc3e1806f010242ac97393b30cf21d94099902cab4f59bc92688652abe55d43369675059a521c81195a70c3259dea548beca90f229429794870f9559d634f8464ace70e949d98448ace351ec5f6566f8f0e2b3c9338becacdb18645678b992bb22fb2b35c86b106a572a855c24f01fe4b6c5f384a9215511961818464acd30cec3128be6aabf17acaaf566795022b3ca628bf6accb0b1c991555facca2e04aaf8b2484d70b1c1355665961e408ab31cb15156a25d457d5661866a597e181839aacbb01c403a8522acb70cd4a145529a5de54a283fd07f0b31596631284f6a9f353e49df54e783a214bc19a94e6ab13385411a8e34a77f07442979589277d10862118420a4cf03ac32d92670d414fb607593ed12e9595e30c9322a9a31a8443187a529a219843514b0d8c32186c5864fd19fa208d4830565588821f1c29483a51db212bc0568e16a9f715440584e938cb23a4a99fc4410f8e3b64251933e9c371c44a7d4e0b9c3608ac705551faa3e3f1a8f1d51723c5594e25184a10e053ace2d18eb2960f0b2c583565193d657c4308564f8c6e18d4058564d9cee0912b25c839109e22b2ab6c70b0f12131ca0994510e0618dc1695347809655b295ec69b0c5e0f7c37f92bd268d592630c8bfc9cab153c33886f928a2077c969801d1ca9554634d89e30dfe174c0d89550abb71c2c1ad95da960f0b1c583564784322ea2b22c619177d590634d86210c5e590498b56438e161a6c310862f262e0f7c37f84a706ba1562b20d64122f94af631785a307e2129c76d92bc8de31104294896d0a4619dc37887c69eab203c3d782fa9d333d5408d8e98ac83144498c563f893a133ab1ec70b25f20e7a0f2c1e52b9558c6384862f28160f7c8c382492c6158ee2ef86beaae755cc2175639878a2a020dbc4bb036d58de61591d1183158d625486fcac6315441b1562f83461c02b16d5a9223e06ac381562b8c1e18442d38448ac534cac5068700828b05140d481ab0e0144a62aa91288887110cb12c6350c1929deb028a769b8f046c6e356238dea269c306562189fe42e2a3cd5f900e61d94a3c8032ac3f12bc76c561d8a12530c26c8c08ac3717845be56178c362c7ab08c69b2c21232e4658322975f186c5814b89975e2ccc5c44059837a0162b09c5330c4a46923e5c7cb016158462d1930f134217521b5c32306d60ca619181a90651583e30d8b22807700dc01d8d569f0f3e1c2058f96884310842cc51018b524402b06c61b1499582e29e933ea8c7518c24151018eca440403995f8a89704dc29584df088e14925e7c0af28952ebe5d78bcf067a2dea880c7650c0e17f405091008e531b1c39454d9892e53621f6c3b707da3b62b04cb150c3a2fb2b03ccfd170153b630f9383056a1832a21c619180150fe30c8a80a80b17a47ac53538b8a183a8c8c6c90d962e9a8b8c627232144062d395f922e218f286bc43f2705431e7be811b1d89422e3658bb4961f186c30c8b0ea08353b4a21940494fb018453e4ddd9bba3ada4cdc06f00ea266a747d2c909a1398e75f908b05ea402a728c3cf2081393e2c984a1099937eea27822b287d37a686b840b218d376e747811d0236376a698c219147d34be69884031a5e00246fd814f1bd137f67318e511c9d37ee6fd84031bf9439601783d49a4b4d4c7754a79a1ca102c206910094ef29dc25e8a7892e725cc1158d24a1ff155cb028aa121fd581625f84bb14fd214e42993c707353b263878ec8ac07580c2d885b32151580e80385af2025522ea4590a2ac03401c202900a83c3078430742b5856a095aafdd5f9228607842d39170abf3183c30880750ec941061a69040a1d7086469250e5a1d6103c8725447a4b648441cf4fffa88e3ffa7f1cfe9080a3f8a753c5d12749) (ReplayFast.packedGroup 6 0xc74984561f8fb2354a007c7530fc213c424b800f07a5584ea8b81eeac23300c5ab8345177d291616382cb1489581e0d181a528350eee1dd953ea957506c62885512c9d3dae62494ab1ed52bfe1658afeabf718bc7594a6b98a229aca424f85880e3e12ad3c2d92b4e0b5aaeac0af05ad34c66988a2ea9cf539c0c355bda4fa0762ad3c0af07e90a1e4f88e77050d439600c90e49cf739ec2245597855a3142ab6d23113a23142ab1c49b09324292aafce3b080638e29a7d34f214555469b493a50df9539ea738184aa5b128ca425515894618f29e6c6d527991d1e25787469f47401c24b900e9f33290c3138a509ed712ac2ca4ac195823e647d186491ed554266228b8528462ecaa7cc28f20320a42a59d043223a31424d6c537135946e629b91b911d53d3e36395bd1e9e1904a5950ad8a52333a5edcbdb215953b60dc8a9ea9cf067c0ec484d8a6621325edd1b711d506de0db84bd17b5484633f94e69cfb484473e54e78e0e44d2672cce50d45539636485351cdd538e28b8558a42b136436494ad258a01541e09214a7a3186c9e89522a9bb14ec8f3c56723ce48d2a68c6c70d9230e29a9c61b14594bbe2d189a126a52f8e5c9853717c512069778480a33b56acafd415ba33a056aa50c83908b947ce73e8351078210c48f953fba3a246dca6252238a761a3436393fb1cca488aa31d46309a5524e36393fa92f3048c4bc547d8da61b841d1491f879a020c48f4ba18d8e2e82844d089253950ee8b683f309054fde77387c7074225b40d58014a327154c0584ed98882247ca76801b011114f630f84412326130c76c867712da3b9c0d5853ca7b32ca4987536fabf2184c254829c8e2f093437c424b84964432042c085079a1c5a8b8c6c722e1430e29880832185484604383370a6249049df8182a0ef14c40419076a0af48449004fc7a0ae08d47e351fb8c3e183400a9382a3ef587c3065137887e00ca378c6f106623a3433b88f68de3187c29883310de251f474646f1826e1bc237cc52b254a1be2898c5dd083a17526d4c3350a62187c3859183226e21446c781cb23ee187c19a91311b520e6a8fbc61f0a620cd43859131230647ec4d45137a9ca017430f83350e160e74898936e87df47dc1ce43ed87de0fb2890c73b2c6918ee298862327c60cd438591831b9a19bc31d9131226e021c9208ea1019e4f64890839ea7b356a43e386fb1dcd18ee385833506b2558ca6f94d70c761bfa9eac69f066a1c2c9ec53bf819e56529b7c35d23f6504a890d1830e021bfc0d582af2242447c28d8480a6b317d466850e1a3564382855d0ab0e954c8e0d881a929413a362208e8c91ef14c422087c72346350447b4fad8a62110409885228e7b3eb4166873ca35700c48d54fad914a3fc47d694508c9f21ac41a88690e46218c3f790530c9d4af6a7394f9223d49861038040a3f7187cb2794e2a2ff048c9ea4da9a46e0a744ab930e9ac7358c2db8da888774f044f890008653187c197824f0f860214469806f244a4cf4194917f2c9e10ec30851d3865e093c05b87c311a601bc0429225267a2f3c9ac518983fa398288cd3412c2632ca87dc9751591289e2d1862d1ece110451380bd07420934019813b1651435e31785a32aa13ece31796109dbf188c29693f7136e19bc3358ede9ecf02141e6891e9e5b189410b491ba1f6596448d462d88820e9407f86770c593b7e7578ecba7664b9a1b5c24f042e18cc1b549ad8a762b724a9c53b08b916b6218891a8a931524b388ace8a9316b486b854912a6432c8fd8c15222a06ecb3549538c32152486b85ad1e7e2afc7968ecb0e4e2bb488c886b106a21a439189530bbe484c22e869b200218bc299943b0e09254e3658ac515da4c8c16482bd016e2ad22d6cae128f630222a4c5eb21ae16b48c489530c32432c5b08cfd0d92304486b86190b5a46244a990cb16c226b467e86cb0fa23ecc74086a110d21c8c43187a51ece152476f966292a70104616870912a617846148e5507be461c58c854b067654b461049538c32254c8ccc0eb1811462630c901e8b5b435c55f8ae11d02010430c901f15ea1c242d68ac52312484c72a83df230e2ad42a5833b2a5a2b9a8c4ccfd0d421f44364886915ce1c8c7d985491dbe2ad286bc041214f2b2c5a2908b93be29c272ccb6b1cb22dda811d0232c0d3f26363908a9e5b407c57a49ada04626b460d4e93803a59ca3e8c7cf0fa23a4c3fd45498f8654248168eaf016e4d6400c81a9028643dc9d98549088a5372730ceaf23a602da72ac8ab2c61392611491889b171b1c38d4b879b32109a58dca8115160f1453d49e3a4e62d824d6c0eb12a7498432c8661292524de0748fc891af1c24aea413b803204ea2cbc3370b2d110e2d384428a9b1c442a648d38b4e435a31fc68d0c7d2116388951490071b2c5c343498d920d223c3c33313511c7e200871e8277027c09d473d914a200a37cd65d11a518b649b88d688cb052c39e431980e20c62020c7870df20d64020835d00f3160cb2740418f0e119437c8e490e1601041ae89e30c424e4c8cc931480831e1c38585eb00f2119437c8359163639249ce837f06b60d740a5869f0bea48c42c18fd520223df498a848721820a9412c86e70c4226b4253912109561844859895304de030c3168d93108a01046c549ad890e430415286e7217a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3162012d00d013e356c0598067004a402c6838f570b1205c40ea93050312068c0d0900f20063a7412183fd084a106420f9011200e3e8c80284f1074e0f943f2874505320a7c7fc83532bd9090e6838f57004a402c2c495cf02e3341c7ab80252016162404f8d5b006e02cc0a5817109a2134c243849f093a112c803900900fa0eb418b417398da401a0b8c0252016107c8028419200e0e9c2129011003e0ff46838f570b12027c6ad80b300ce4a3c7fc95ed2b7a40840b883530396400c784829f07d205748098e190e3e04644034171803e401c04f8d5b0166019c012900b1a0e3d5cade90210396400c1f481952026580c153921e821b162480640fb817e326c07d87eb1b5a400c3b48ff52512480207dc04d259611e49699200819718a48094025804a027e6838f57013e4c1c70c409f9a0e3d5c08c8270804b356c6838f57004a067c784838f1d3a046470c80cb0346400c12e809f2aa602e407a814b03961da480c8ff4804b403412e838f1d3a356c05c8d071eae326c08c8e192042400c07d81d303b200940a5817102e615ec2c58f090dca403c065824281f7341c7ab810d200a09741c78e9d023238648108051072e10d407d439784ba341c7ab8397071e3a7464d810d200a046470c9021200606646ad80b903aa052c0ae8c791e12032c39f900f0487123412187692012180c7fa473f8172019c3cc900709161da47fa82a9002a1cec8099009054e48849b844558c8a404a1c7cd0725223d5a12ec25d20190ac69ed90e084bb341c7ab825d04e34a4474e425d84ba052c0869005023238644b182711ff204acb4942718846356c8038e870bee0ec42d58cd52011097608690051ff212c4324864d202640440959601201a108c12e8e9d0232457470c425d88464a2c6d28e18821b102c6ad8455078212c46838f5704ba0434050902112ce0b5a086cd071eae554c22a80b900ce326c8109003056209641a0873f0e6e203444185632b7a0e5c1c7810d03aa06240d087431d3a0a7c08c82711c32459c372410d9a0e3d5c1c7839704b20d0439a90032aa6326c0e5931511220a7c153827120261b9463c810d0952058c70c900f2012396c7844891a00602e403388908563341c7ab90212006554c05c80670562052c76b873505a60a4c448c7410332201e0ca96848563341c7ab90212006554c22a80b900ce577c40388050fe20b4c1498741056206640ca900f25023a7478488912011577e44185632bbd259e801807100e601d4aa48f091fea11f4185896684bb356c7fc825d0fbe5a7c6ad425d88aa1ce43f988590c9209748098ff50c12589c804569f9ff21154021928f2d3e401c806841d0c924e94809569f874e0f22b4ec5c707ed5a6e0bf8e9caaa7123c2469013021a403a915c0cd2b2a401401b83fd1186102c8b6900b26ba4bac804922b1e12052caa94d07836a047470c92531a0d49ae22a926b1dad5a6647f8f08ad2f12248044e8b9e123a2c80456958c9a3fe294bd2971d395a4e3249012ad231824809568f90122014397821b0002018ab46d2eb1e115a1eb438742ad1706440c7900f2546400ab44c31f1fe95a1e0c5818d2d0b3c24b41d2eb1d394fc633f8707127125b622086230f8e184433b824927e225b29f4c185047e4fa246dc137049e236ab40c66b0f8d59fe19e8102acfb1aec7ff44e1826a13844b647178c420cdc148828b01021c5aa7ec6990a0137c61158df0a7e314c41a8912d0a3d49b632f866127e1346e19d933c91b71bcc46d4103820603848e487a30f4a48b43e78d1b20f1040e2988087066e49040c281b5020513ce30d84f291a70cdc145431986663abc1278be701fe3edc4698675064e12a46a5914306313ef61998621049e2f9c07f8fb71f7a12a48a194fca0ef188c93690771fc159ee3108eaf049e19e40f0567983722f6a0adc0e51a1a06e40ad426b8c36532410087a90f3a09aaa5ac6c72969577605d91fc9d8f42fcaee8ec6839302ec0e449df95aa277c5b0567591ba2ca2494c929211927ce27c89f2a58314ec960929cace3146c4d355538752114443f955300f9037e33b867901bd55ee046957b030d59b60dc856eacd714142ab56638e221b8c1be8594acc30fa425785948e53583c394565f84022c8a772cee51dd1548e30d9522a5bb4b748e4434989ba14fc1a455938a762f7a9adc68f05ee564c42451c7837a471a162c2c504024d6a92bd4c9058a495a34ec0e90d3a52c63d28811296159662f282c70432495ca6454b185da1994a585655a35659ca759c621281627c47595419880a3fea9ddc2cb058e2c0a83ec7d70f5a1f0483e50758d8e290c6314ffba472018a688cd1105ea356a1e1cffb04760f0a7fdd07504663fea99fd0030466424293bc06d09221d12922c7390fca083c2d585f4999b272466651fb84022c0a8d1c6d70da60b6493e920b051d29ae6788a6a963f2ad458f81bb16053e162068f84a1130cbc38583592156463a6d4c3031b513a36294861f2caa4cfa078c0f1205935061659276910f222c67b486f866214ac2208e8d2346350433b91fa8eb3135c3ac44f384021e9a1f1c4d70d1614ec94e9089248a221444388891022207441a91d109e615a4023886f07c650622c8c59122ed44f602593bb21920a1489e491b90c62184412911b12354e962e193a4ac6b12242268882ac63) (ReplayFast.packedGroup 6 0x107c03188ff200a1cac39794d50fc21d4c10f810720ba3a740d78fa2871f000470c844b08c60e1e7418d5a843f486c24e80011c321d9c98e821f1ff2482c1568d04843f000470c80c903161d9c093850524360e1c80980250582400c159900d043e401c1db84192626168c3c7421f831601a424c821e870f009415782bb1ff20b04801433f8a0a156a160c0c125c5042e278968280fb01f480583af04be53348099177095602bc64d86491ff20b041e7852d021650ea160c3af009a4c041e8852d108a0b5a12fc415201906260008e19004a06bc0d281ab1d3a3d5c784814d19e501f62b1900b000238640129005201a097c0c4943d017e073439890090f0245b420e807d091a403c2bd81ab1eae3c240a681c280fb4044012900b287a1ccc4068563039a4024441864d08963fe403e914084bf403480285632016034601281cd201201d48b689eb083a034480841cda87a4accb1a414f895645b44f5851b083a40042b040d18c8a2ca4809407f894e269c999844b1ab602e4260407d8a9a49f2000c0f50002158c012814b00fa356c0b781651eae3c240c5807f200a034480580c3038604263bf872f2879034603f900500fa356c0b78f5702ca3c240c581790002052c2b18025193600f405d81c30efe1cbc03183fd1186403424f84cd08ea225a03fc07d1ab605bc7ab81651e12062c0bc80490296000403f8c6d0ac6009464d80bb03861e040688fa7046a3fe480684b5112d03469928471193657f413a913d1ff23fd47d1915680ff01f46ad816f1eae0594784818b00d2052c0008563004a402c06181c30efe1e0c397880d00fe401c24591fd2c023c3404f82c11f4e4d1c7fc407f80fa356c0b78f5702ca3c240c580010ac600940a5900b0186070c3c1880d0efe1cbc0bc852f00fe3c347d392cb2712027c9a38963082e17ea04fc44b08ce5a5c260407f875e01f46ad900b009201bc1fe840f20220344ae8803280fb0004297814b0ac601dc03f9005013e3d5c03e900b00a20ff408496010da60ebc1f995d680a302cc0128c5900a21cc4807878128c101f603e8f0902ce01fc80280011936403420f846f112d04367fa83871ff101f604f8f57006e02cc03f90050002052c2b180251dde1dfc3be872f0e6e316403e83fd08964612084c52f0b3225fc3cc9600813f01fc802814b000205740e681d11e124a5c08680b300ce402c04f90110212034c2458489200e402420b916c8213402c05980250e6a1cac9b88c5920120ff48b6960081a7064c01287530ec61d04903933905260d1c18483632005027e0c98037004a103c0798c590896113c39590090ec63a94282933b08a901fe0598001201a01fc74e80430782052c2b1802518d2402c2c48f5719e61dfc3be872f0e6e3164955807d11864044225957c80ff4034000814b0ac600940668115201e31a480585891eae06440e1877f0e5e48ac62c4001804a090c1fe8001029e401404f807f0296034c22584631ab6010c079cc5901661d32069c0012c7e027a03fc09f000201fc23187f480ff090c6ad8001013e127403f824307fa0094000809f093a133c225928304b24e5a03fc3fd1ab6009462c872d0e6e3e9c267844b250601fc12c825f1ff24ad4905409f8002090c04f80cd201a109408480d301e504260a79005007a402412183fd004a052c0848d5b18b202cc228874c821340348048001048610648038491084a40440a79005004a05bc7ab80bb0bca208204fc0010486027c212900c813f3a74804809f2019034e02795ee813f000412183fd004a10648038109013e22fc6ad87e712c657bc8b980d32451042600082430832401c248901100da053c80283fd09e2403c250810902960afc7ab92fb231613fa15fc4a1007a401c00f80250176063472592ab10421cacb0187630e824a8c149900301620cfc0d593391e11042600084a1048610648038491029e40141d483fd02e21cac3ec8109099d05c60128c5912c657bc9148d5a829f0004121841f2019034e0b281708003000480640518186009401b8c590e5a1cc439b878100fa4dc4777844b1d15001e0c880c3004a2024405968f0e5e1e0462c8f0d2216356c15f8fa724523fe2001d01107b600943f2872f18b2018c6ad800712c657bc42e9603055e4972000d00b072e03d40128001200a3d5c12183fd029631a46ad81651e1201a40c5838e80033d5c028800125163a72000c243082a401c245842301860ff4012818d000613c427f900f2316034c3988c5900c6356c00089632bde0274149925c81a7155c282818d0296483475293bf1e1101461218415200e122c21180511eae030c1fe80f31efe031406980cd1e1239cc74e8069000613c427f900f2316155c28284b7241a049c0a78d5b1b32119c6ff44b7804a1cc404e829318b2356c4b1925d2bdd0e5e805824307fa00941cb900500a2105480384b7260a03cc8ad900f018a3a74278876107a512de80580bf200e00940a5816f02ba356c784803718b21cac39687630e6e01f49b8844b2012565494580c51d3a064c00781271cd2403a1cbc0f5004a052c0b7839687cb1f64940439798d2356a1c7c0c3004a00f4a1e88f10e561cc41b78781038612dc3a08293062f0b0c16b8ff884bb0b749b589c6848713f480640d181a603441d78c9b2d3907562f08aaa82e3041c784409fa5be)) (q (ReplayFast.packedGroup 6 0x470c8025083e108c8059011018600e4031801f00061cac3b387e10ea60f9cb0191332006063cac596191fea00540d581af1e123a74064814d263a392c3db810480ff0ff40039009001a401c248806d00023864012900500fe1284212901101762084955801f2c061cacb458741052602c40d581af1e123a740a682be80ff003403f40b384c61caa03fd00507fa401c0039009201611340008e19008e124486d400d800e40240128799200a0ea4006900b0186113403f83fd233d01fe237800d895615dc957400780023864806800d1eae001c6ad8153007e58cc0038d5b001a3d5c0008e1902a600fc0f19005008e403401281070896230c0794007801a3d5c03f900f032202cc231900b00fe04240a580b308c6402c0068f5700fe403c2b2848d0186112c0628007098101fe0689007001a3d5c05984632016030c80680011c3245b408583fd083a27ac78488ff0a0a01fc2b190010aad04260068f570186009480781090aca070a085c1ab029d03460008e19001a3d5c0a18f09031601a408580d10166118c805844b03c6401403a8171052602c40d88151200505c61ff848b074e030c02387410fb5050e08580b308d611a48068c9b028605ac372857908fd050e0688075021606ac058851b18ce4cbc00c8089004e0d7c2b0410b8166118c80581e3200a0ffc245800d1eae030c22580011c3200948078109032215940e184c1029a202478487e50216347a068c0b308c6402c0f1900507fe122c0068f570186112c0008e19004a129c21c900f021206442b281c30982052c0a688051e12003c94d8e9c816700347ab81e3200a000470c80250166402c06180d1015a121c25284a70952401c8078109202606442b281c3029605340458f09003250f441081430e56141441786270a8d034606880b3201600347ab80011c3203140b89007228239d4282969882e302cc805848b03c640141d380d10a6600347ab80c3000238640238431004a3274a1e88210e561f843b18d1f0d2205c42b1847f1e1201a4064818b029a049c98e87152986137416f859f234105c601280b32016078c802943d0e621e0424580d1001a3d5c061900d00ea000470c818901620a4c0b88f0908fe146cb3885790ac200bc00e83bf2c9e58b4771808c82e301a40c5814d2bb903460068f570166402c06181e3200a000470c8025201e12340c885650212070c0e3814b029a0dbc0458f09003a102ca1e84490e56141441785470dce03441f9900681a3402c0f19005201a01f406881a9027a2e24801410983c640140128108818b078c80283fd07fe45b480340b3801a3d5c8069633020d0036806800d1ab602cc24e8463032902ce0f1900500ea009480580bf287a1cac0599007094a0314058873b1a7e068c8078f09200612349638151854e5a4414f40c5804a01d4806900b0166401c252916d083a4a4474e81e3200a50f439780ab201602fc062900303320544aa9920b2c323fd20a8d0112d2a402a062d01120160aec22a40b384e2122c80680b3004a078c802943d0e561d4c39780bf07a6403c2bd847f0e763c24149806903261d12059c0011c320314063969a801b078c00683fd22da230a006c00103c638640068f0902a24014023802501e6112c0cb400d80ce40340008e19004a05fc74e80c7001a403c0cd8171125e0a4c1c790071f4613c40599216871f58cc8064171a01a05fc74e800d201e066c0008e19018e019c0f19005004a402c01f80b902960e3c2469007094a45b469f83fd083a0a4c8f78170871f0ffc245821f87a613c43ae87e920b9078e80680011c320094a228d5b072e401c0f1900b007e02e40a981511eae3c24b008ffb0e5605fc74e800f001a403a0bfc0d502fd078e8068397093a107c10f41a18afe133a086c0c9029a3a7c98e407f89560edc8a0844b00ea000470c916d26da0ff403f8189035606940d8877d0ef61e0c7848f5720061cdc406814d071e4e1c8058ff50c121304247901280ff168c05885590ac24f648e693ce80a3000470c81a1034e5a647ab403f80023864233900d0912402c0008e19007e00940289009089e03cc1fe9601081e0ebc3cc9011201e04ac03e8ad922ee13ec90094852592575482090ad079d0146244900b0172000470c803f00ee00941cb90072c025064079872b0e5a1d4c3b1874f01de01447ab84bd00fe403c1e9827080ff000401280b900ee0e5c80394190e66203424583b100ea15ec03f847f0219014680580250002386401f80f308ae12241e081e300a2403c2b1847f295a22dc7844489a01640140128c6888df01f427e4467818e0324b42410d8a0a04347844397882a45b219fc589067e3d5a10fc45f020e3a6c7ab41e3800238640a9856500a104360008e1902a20324395872d0ec61cdc0868126832f000470c8f0902a200948028c692016403424e81958b12133a086c0011c3205440cb8195201e400c25389571daa0432083c107200e000470c80250176087c39587310f020e5c0a581531ab6078ca20851b1186403c1f9c00f2d050e5e24e84cf067f00942b1857703860644807421f8176000470c8039093a009403183fd0999041e0008e19004a3c24064814d031600e405d81070efe1df4397920500c6049c19f88c2820f401c05d80011c3200e4784818b029a12742588431004a070c2b184cb07fa) (q (ReplayFast.packedGroup 6 0x112c0018f57201a107c645400b8896001c80480031eae113c2268d5b200a01346cc93c51a2e052c0bb8f09017e064c0008e19018e401c0018f57000e402400587550eae481493b81270526141c80781a51c5612bc809829b05423fe41378ff4801712c40008e19018e001c80490070922000c7ab806d004a0f4c80781a52c0200e403180fb01a61caa001c00b001a402c2b280c3000e4024249819100da000470c80250006086c3a2874323fa1dec3ab9227029605340e38f09013e003401f8d5b001e40149da804d0112402c003800b0a6632741d780111d3a014480690131bda192432080ad1ff244e4094858d04fe346a008c00d007e356c0079005009a022412c806f01aa4a6c2e68033027e0c2418f81dd24f63fd2001c00f200a000c0088e9d012a027ca679013053601fc7fc409f801a5804397800d2016030c0008e19004a507a04ac00d007e356c0079005009a01bc005900b0aca030c0c88533000e000470c80250efe070c0e3814b029a0b0c04493b51e123fe4137827b01aa4a6ca9481fb0a3d0046149800d0016402c2b280c3032200940088ff900fe404c02887570efe5852028c0011c32031c00790050006002c012805080ff0a4c006803f1ab6003c802804d19360a9c15090031fea4ec4137847908ee0dec16a4011801a402c3248011202501461e994cf200d00460008e19018e003c802800b001a402c2b280c30322009432682c32022071c095877f200e1d5c1e94003801600348058565000e40240128003039a4012001c00304be401a001c00f200a000c806400f800e4024005800d2016159401281cc80070ff4006803f1ab6002c805856501860644012842300061dfc404807f038500360058191000e40240008e19004a027c8028047001e403400683fd08320254803400d801e027c802800b000e40240008e19001a356c05a84511d06004439a400d813e003480388c30189003600680512019031600780011c32027c8028047001606440039009004a025605d92770e5e018a028c00719364d741dc801d005e127c00f93a108e6286436b816b028e3cec044401f88ea0fd4046400d801a001c804809f200a0ea400580011c323c2428388b70eda1fdc43f83c511fd00360008e19013e4014023800b000e4024012800d1e1203240a68507003e03ba006c0bb00a2003474e900d0b02158c00780011c32027c8028047000e40240058493032214cc03680252bba1d140a5872f2536018c28f88c309be4d72006d00d00a216042c38563001e000470c809f200a011c00390090016124c0c8806d004a326c0638643001a485c0a58d5b09e2401c9ae802f003a0ee40a3808b1f6a0222028c00f000e402404f90050752000470c80470016124c0c8806d09a61344225849f01761d143ef88c3078d007e3a888b6801f02540008e19013e401402380072012002c249802501e60ff4031872b0196401c410800f201a3a7421280c500a240447fc801f07d2580a079c09f200a001c079840d1186404424f83f90b8602f492440f3813e403404a80011c324014023802500c61cc43c084fd067e052c6d24051800e40240d3895900a1032e20c900c818b0a6414a829b20063fd48098073263d027e005819100023864012809f018a3a7407995710eae1dfc0828293012a032a082c00b018a3a7407980011c32031c00390090926064403680250176485a079c4f102e5031606283fd013e001c804800b092606440368025193602ec0798f09034e0414808900d18da041c8038505075a4a6c0a481092bba49dc2b185350fca0fac2d585f90d6a24e4269410980e20a4c05884a320260a9c15096892005041e636900701e63c240da8107000e402406280bb07fa027c0058493032201b401295dd0e86158c3f892850896134a083c0d5034e01c400082930162128c809829b054e0a847fc90031fea0b5c18f93af066a077c9a24105880e05ca079c0bb0002386404f80072012002c249819100da009428388b7241a1d8c04e877b0526032e0e0836f062d031604f80c51e1201c406581a7000e402400584930322000470c8025007202ec031872b0e621f843ec80110f020a4c0e180b1093e401c1d688bf0a6a10da065c00b000238640128e9d007202ec031872b001e05ca062c00b000e40240008e190a0e23fa04fc0011c32052c0a994411ab501fe0a5809f1b310036228896880174034807800d018a5804807807f00150316807807f0002386401280c5007202ec031872d0e6e032c25085770996112c2388386819700940008e19201e00e405d80630e561d8c3a9800720120034803849100da00fc6ad80f31d3a031c0c681050e82032c0d581b11e12400c1a3931c81e7403c01f8d5b001a401c01280011c3200e405d80630e5606bc065818b2d19032e0378007201212441d687e107ce01b43a08293016212bc065403f800238640a9803e818b0314250807f020e1342062c007201200348038491075a01fc8028107018a03cc1f3806d2016030cb4385ab052618a480984af00ae18f2083d005000e402401285630aee073480540f380fe001c804800d200e0eb424887e30fca202406285630aee402c061844d098103163f880072012034480584a10996112c062843281a31fc46a980c58a0a015c2ab407f80fe0ff40039009001a401c1d6849100da) (ReplayFast.packedGroup 6 0x1a3c46f81b7159a2f744ba95b50f4628ac88d92b110921bacb348b90836f06dc5f2829b17760cd41b38be911be2f7453d829f2a790a8614d8bbb06ce2fa433f9574836f2e4c0db8b91256222143d287b928be520c07081fd1a9228ac06a935e836f158c14d8bbb06ce2fa4387867f12724d7c0db88df25890a6e14d8be5169a2e4cac9942e85370d9c5f48b93169a0d1414d88df1bde2c2c19791bb053f185c062935e85372e445a682e117260d0c5ee8bdf169a333453d429585ba3924867427f86323ef2138c811104a0342131c6c91f61097e17f80ee848f110499a921906a1079e36486cf0f823db4ad8906d0a82079c76742438c3621d210fc73b1db61d1a10dd4890cc252320d9c4d724b1059e71f86bb1cd503ee0748c14814f24dc60a403f8a961c241ef803f01f60bf201fc03f0436029c27c899c80ff178c578403f807e27440b3403f84365734053803f084a17e201fc0fb060200040b3821b2b9a00fc053854b0a4e090c280841f083201fca1b81b30dee06a41238dc30eb6087a123ce451c8638e471d8df703aa53620d9c1b30262370c1198e448487059c10d95cd1b8a0fa407d830112c5073e6b18dc0807f00fc07a41678a9603ec4688709290a223c381867313ae4b640e7403f807e19cc334869713ae059c07d87090a4e0f64009403f8a961c2438080fb007e06a409b8a02807f00fc10d95cd0a4e152c291921b0e121c049918337043f223c07d821b2b9a128c6e2854b0a4e3eb426689f3002502e605c926a843737142a5870904363884381867313ae067cb27421b834603ec6e2854b04360a7415d84a906c624ac0e9421b81f6223c339867113ae4b642b6854b01f6521400941cf8ada004a07dcdc50a961c2407d821b039e4be405886370e05086e07d821b0a961c2410f94130e05087e2a5821b01f6504ca0d821f06060e6210fc21b1f5503ee10d854b09da1c2429380af015a087cae6849d098a594c25180fb1c2d087e056854b09da149c0e884451c2d086e29387091b8a0ccc1ec8669007e3bea104cf8d08063e22101c1b90ef107feb278fbe83c70ccc1ec41ddaa4e54620e6caa3152e2a044a98aac838f1c2c4f241c385964d2a0e0d01b1fe212c442641afa2fe14dc7fe41a18e121a5c27c9380833714b47da4199ab560b5a0cbd29126560e7a0cac029002e350c1024193965a0bc20c6c18d0926126c877418da1da125487e418b9b4a29441f09426831303ac51b417f880e39320b9c3c51f9505c69388cf282a756dc7e94151845640920a7c357139d0536b01937e828f08045924143acbe3f5209fc6e50cde0c8a095c1cf2bb633bc05841279652085a085d5cb236e501a083c209280d04160c1887b003d03ee1b692bd0ce6521a079c32d048e0d5419340ef84320002069ce1304563892068c4d919ad032e06980ef01e6032c07d80d081e703bc069810501a203cc0708dc3020e042655694a91835041e67c8f8f03fa218c3dc80d4820b03bc0698105020e277c545410781a603bc127899f03fa4d9c5b04105a95249cc55680e11b8618b47c78a9f10c6136440888251416139207dc32903fa4d9c52f94a916c1032e07980e10196370a079d07313c5032e06980ef05be032c0fe82eb0f5a21b42f586a6819749040da8531066e4f9c06a94670f761ee415e88650f9e0ddc35280cb0d02363a077c61b2c1a52a458a40d58a620cdc04393e9133d034e30c9677287d034653494a9173d032e5e094a914e10326040828c818b14b49c440c3845e419205fc6212c4902ce2f09470813f186ca8340938a56236a03fd2eb141a54ac290407d882e4792028c2011499004e9dd809305b2004c2fa82ff20c5004e2d5807d2776024c03f82d905fe32dc353886328d63d6430d8203124e2c64028927303fe1a1c26b82e901c6216c1d5801280fb4eec10382d900f90256296852f0a91024e2f5807f85b22c1c103965f00fb0bfc7dd405196461c9458c403f8a96223c15d8e2080733e94b3e9200804b3a4408d8f4c801f57c4aa39534801b382411a8e2c8017002c11d82351fe5002e84182391f89001e37086d3212e51f2001d0370b6643d2000d00d00060ff400080072012009420c84152016401405f844d0752467a001c00b201600340018f5725764032005c0072012002c8028025081650f40e6872b0e5a158c3ec80d100ae354c5f0900e801b002c8028001000e4024012849f0956402c807840b287a07345ef872b0a6a587a005c243001601f4000400b98da00060018f5725223a7480380072012000470c802500720034005800f117d002e0008e1900163a7406380072012401c1d68491004a0ff4b00803f201e0f4ca4d8754807f000c8a68f56801b00fc0058e9d200e000c7ab84f1201e403400683fd229a5802006c0011c3200e40039009200e0eb42488025001a402c05f80b300c5003680380031eae001c804802522c200342828471250a356c3f9872f18b100fe0008e190072002c74e80c7000e402480383ad0922000c7ab8025200a230c10f900f007e402c8b08505219a4a12023c7df079100fe0039009004a50f41f2872a801b000c7ab857b1db9002e0008e191d3a031c0039009200e12440018f57004a112c005900b001a4014461821f201e12840d04011808e4174007c7e70fd245cc39980932b49003674e800b2016)))) (q (q (ReplayFast.packedGroup 6 0x4c44044444d838211344388e71245204447198a9688e31ac433e444d85d6070422684710382085407a8a9708d711ac86c44718e1e19fc0888113003200bc056808907f60ccc3118ccf032e3f34237c473084d11360e080b5042a0704226846b87223ffa226c7f5089902d60888019011501ee05a807b1c4631ec39a4469844e3a14918938488cf089c74292312839118e1ae8fec88af012ca3b808908e650c222ac20721b211520a7d2b5029d115626981b72c0a01447f4444f897a15bcb2b81b52319070617581c1089e070438786bd0d3230a2227c5f118510bae5ef8061152d07062d581c117be0bac2fb870f0cfe44d422784d30a5e0744727444f9b3e479453c42eb83822f7c03082ea886f48c4b2641c183822c64b2c8b6a85d72964b2c8a48842753ac44f41c196d6085422785df0d62115437385ab0e1e19fc33181c106760d2c4f7859b174644bc4fa84372cf60e9485582e305ca0e0c10941c18c4e1a2c387867f0cc60d2c5d1912f28662fdc0e082ea88ab0cd4387867f0c42596c54b8c2d18424844ad98bf718123094b2580e909b2383a175c2eb1849113e310870f0cfe1af463b85ab066a0854b2d959122d6113c1c8837f1cee0b3422b85e508c611545b444638b563e7ca8a910888af2dbc2f28455843240ea227c70f066a19fc8bd91350b56065c2278a6708a346ac79989b2889f05ec0bb844da1b22a5a219c21507020dfc7ff8e7124d248bc86c44159e66109a1f1ce7124d108568a78415042a2e021c3c5db2a45085638791510d8219c433a86730cfe451c21986270d8e105438791510bbe0854199844e842b1054387843316d60ff4313838722a2177c36083e305e21ea43919523042a2bea1f1c70f082a10cc5b583fd0d823ebc10ac2150866189c38791510bbe1b04340844c842b189c30c8b57042a2d841f18b76889f4f4457d444d8d8e192c3fd88c8882b1054219cec908662df221bd3b31dc64d247574433870e3b2483894f6883f08ac7e94387870e3b245288a01070e3b2420f8bef01d22a0a20fc3871d9229445a7841f229e10dc5578aa52b3a10ca21bc0e9183a305425e84338a7642bc76e90b6883f0e1c7648c0b1d920e1c0748a98883303bc20bd2311cee0e6a1c3c387082b1c3c8a88ec90432000467882272462088c73b801b005a1c74afc4387870e104e2098b60870f2d845a78417082a03a452c838714b9105e7648b6301d2298220ad14f2ac22d921c3c53b0c4e0e1c8f384bd07c5104e0758abe87e71c3c33f83ff082a104c89a83f2882b502457d861b0435104e50683330ac619fc85686230aae484489d80f51b8638046ec81b902022afa1ffd40728122044a508b5687e703d41f6cdc31cd90f06387867f040e39c48d583c124d206dca5783ed0a762ab21f6ce6d21d203ac1e28a3d226a2a021e0c3c10be2397c5568a5f155214ec10c9038878346ac10381fd0e1e19fc35e869913660f047998fcb226a28f21f5cc2b2a1230da1f3c20116310f9629a8aea87b71784b0d8101185107560ea8aa887a71c242a8962f11ad0f1e1658a7085df525c177421393d6084c21343bf8b864d94a4243af855e565a1d6d6292bc1099e5548a5f04323d720d7caa9147a43ac52f413b8a761b1c73783ad077e052c29d83af035e099c879813b07a622149588b7c8277187c37385630a52110429e8e8d079a19dc1508ee70276582c8568bd084cf43cc1d781af0be21a641df861f11ba168c0a58309078e110451393350742268476c8625047e176420a8413253a1af414188850e1e01dc3cd8baf16064eec13343c7875e06bc2f886990b460f1c09188fb271a209c312881d0ba60f6c96643c78a761a345b9834b29da47b20d7c3af078e06bc34c83bf03ae168c30f8309036e12fc960862518e24c3c30690df22ee500c75992ee835f0eb461a81b7182e12fc0d743d3875a209447d8c34878f0ebc33f83bf0c3e052c37385630a5211041e38e8d0cee19e43388ee72296285a1e3c4410a5219fc30f85a303ae1a649fb867b09a2285a1d7c3bf0c3e0eb41d78c410b460f1c1e9852908824cd49fb86250cda19cc33d8a1709624b021e9c3af0a760f4a1e3c3bf075a0ebc620814b0a761a341e383d387a622149588b7e87a70ebc41288fb186d0f1e30f88dd266a289c3128728875b189ca8e8387110a22243dc8811106a53141d68a8a877f052c29d8b572562222441a9666875f14ec363863f1e9d0eb629d84d707c6139ca3285688757186432f92c487531a64ab24397866e0f621cac4bd2a7619649c7438f869653fa14ac6c70e361ecc14a94b4870f12fca6e42099f0a08221bdc6d329f10db647289c68583063c16040c9866e03221aac0e72cf10a1e72f8286857702b415d4347807e503219fc0d7022104ee016813a864706a4b1841d78c62075a18cc06723f10c5e346896e86031b8446542f38ce2588a175c5e505e50b86364903485ab1864b3242c38c363ca215fc5a707d90aee0578f7a8543168c880429f872a1994aad429b8c3650120dbcb4d036e2f7416e8a7b199a2f7a0dbcbdd036e14cc1b38be905362eec16e8b931346237c19d834b0dd22e4414f95b5159a0aec5f2843528a20a847f887892a424ad410386bb07d21e1215dd59317250a7e14d8bbb065a06dc1b38be914564d7c14f90ad17c62f920dbc2dd1726) (q (ReplayFast.packedGroup 6 0x3c052887d02260e0c1128fff07220dfc26795431bf6029400783832a2a0854a1f8225001612c42ef8fff057a0dfc1698657109e35245f38a688017029400780890e1e1af463b8673031a06542288fa502de062c16681af1dba133ca8a849d093e002c21589072b2a22740a890412b0e3e620d7c70f042a003c052818d032a11447d2816f06fe0e2c10986bd0ce210b421789eb015a18843d04195879e134c53c81b6831b39dc4e88225070641420b7d2c902dd062e052800f022602b40b7c4cf085d057602b83bf1ef1034e577853b07c902d61e686990b961af2052c005014a14bc38781d120fe406c00784cc814b003c002807b011f01840db407b879e03d40db8dc3151658e4729404994aa029452b4037879e00d67bc81b6800b0014ab3800f0e1e00d434b803702de46ac9ed8f3328363e54a9f8463084d00de10a80350112001429780f52ace55b43718fff06fe084ca0d95430a66154498a815c806b0854002852f01ea149c37186df2ace003c387867f011e00d4506857321b255cc3588495006e2e1c2138907035e06ac87b4037857e4db201ac08f006a0014293852f0dc6559c2b182150972131c01b837f24623ffa01bc0f5001e1c3c1b7839f1cee450c01b957d07f63d7c005802f003a3e64088808b1c16034c86c8009054e063c24d8318806f1c3c1cf91431cee03d40078089006e002c024842b1f3205444838110806f1c3c1cf9143042a39dc07a86b11b861c3c1cf800f011219fc70580d3033a0544975833f022602d44b98e7b256a00247088d3304b200dc6f8807b092e06320a8ce1102a213c46ec408f806a0014293852f2ace085433f8585011e088c74283cd03ea545c238842c811f08541c880f51b860bba01ac215000a14bc2939567001e00d41c8858508a2397c07a83fd0cfe1ac4b0991ab040e39c49ed8f330066096408889250096370c0048dfd1c664a0a01ac70f001e00140b786e3006a023c1cf416f8ae646ac799847d084d023e29386df2ace12e42638353228658aa024c0f5204e294481f8e24806b08540fe80050a5e03d436f800f06760dfc995819521b200d425c84c708ae4b9c534924305be1e8c916830d047e438c10340358a4e15cc0d88561095646ac20a40058e1e19fc00281e3040d0016387816f0b2641fc10a818b2ace0ff42b1832b084201240478fff07160dfc10983c3000a4c540d58ea101e9001610a838b001e0dbc07a814b030655ec01a800504ce513c0e442679bf60142002c00504563d72047c70f077a0f0a024c70f02de559c0078049086e57cc1114049842a1c3c0b785990316559c1fe8563001e19fc1b78fff254212d414080350092023c86c814b0392099a195c3ed02de559c19589b2877b10dc5de822286571c3c0c5800f07ae378402683bc82bb0cac0ae400b8f0a39dc00543ed803a1c3c0b78599042a559c018822323563ffc33f92a1096a4f841e1c70f03160ef686c8c75090d05be0e8821507220e04ab3800f0cfe11bc1e183ed08ee27c472f956d0446274400d81f501160a1c028848f0d62240c30a83bd02dd123eab383d71365121e387867f02ba078c0284477842a0e447ff8847040d0fb601891ab07d911be0e882150722559c5de887107db088c7ff43cd844a02bc46243c3908e074438780890316370c24340c58c460ccc062400f801e14b4667800f042a14b433f83c30c3e523a1e1c00f042a280410380890a5a14cc07a832b1c2228b41638fc10716265a195c7ed00a23ebc768946a83174a44506859282df38447f78a42801f003c500816f0112081c0c5832b0fda01447d787d324650cae7088fc1032f0b1c516418b82de28040078207042a0e4495a811321b201440aecdc31c21003e500816f0e1e0ccc007832b02ba1af48d5869907ee397c1e681970786389c719818a879b1c3c35e86990ce231dc31182cd04da07820aed0ad065617dcb21816f1402003c311832b042a46aca5790ad0cfe1ac4b09820b0096057473881110666155c1e6828d13e21e5c0db432b82de188c00790ad0666280410a867f06561ac42f8961327b639c472f820b02224bfc02583ed084e130c2378d4b2276156486c81ab035d11be856816f140211ba1f6c41b2a150f361c890d915420fb2195c16f108e003c8568a01042a1c3c35e91ab0cea1a6472f89b327b639c423b83cd08da044401991cb085e07ac1c8837f015a0cac86c81ae88df370c2ab848e801f0ccc31190ad140205bc10a870f0cfe12442ab916b18ee44ec24a8fff06fe003c62881b722964e947f1822b2bd5003e856816f1402188c42384910aae31dc2f8867f0e1e0854199916b2276125450690d906fe553c628954303563edc00781af276a11ba24ad1e3288d124e4f88e770511124610a84912836590c1bf956d1ffd12466e1848fa08239b223ec4ab26da17c443b416f940203d20aed16d26ba11f2002cfdd042a494c74b814b06de00f47258f5307020e440b7815d1fb63ffc7e08d571e0a27c40028fb8891b1b248f444898fa6527460a4487840e376470881011f5d11ceaf28224838312fcb36408981121c3c34c86bd0be20baa044c2150382022473881111cbe21c454b844da1b20e447194089838203d461481c101122a5c22680e515c1113670883e7050e2dac10c8e228113070422682270446397c73b801b0116) (ReplayFast.packedGroup 6 0x5bc098813501020a843068613049a005437c43ff92ca26d48d4906c83df01a4035922d03de2634504906d12ed07be916882300d201b40358fd90a1e3e444c141e793f22eb430c81e6831701a40368067141227dc7ad8ea324fd0126024827507e61c1c2ae897b0da6057c040867f141e05bc95281370262147437c84472bf207bcb3a86a90d5a1aac50d96511f3e178c216818a82df283c1f987071326288c034895513a655544fe404987e61c1c369808700ca01a4035816f0092263c1dbca152c922eb4363918082df02040438093025e04cc12780b7024e0294150919c809301941f987070aba1b4c040808702de0124383897b0da60afc1d884290d6a109a0b7c3f30e0e15744bd86d302be0cdc1ff8031005e169c22383b7223e1054304816f2a4a17dc3b5416fa43a1adc35a816e882b49f4ac143ff80ca0fcc383855d0da60204043804987fe560c02486f92baa1122024c08700924e9c09884452cea450a1ffc15f02da020419b867f049a09bc30580332246036c33e86a90d321ab41138efc87e705b433f839687db055c372432b93ea0caa1f2cd611b7e16dc6d3432b82aa0caa1ebc6e9125a0b244cc43c380ce01ac16143a9921a1a3cacf438b92c224c4a89898286570e2c19883a90656019c03588a91132228c1e0c8cd077f1ef41dec79d05850ea6034806b122a454c4b5432b81d20c644be430d8586555c93c415582aa28740348067061a22d41d488f30a1a24fa186c30d06560ea4449432b861a0cac40c87ad275a23841d4c3350717055cac8432b81d247444f6430d83ba1dcc8cd881301d63d820eec06900ce3ba20acd5750cde3aba0aac15502b2077446a815902aa077450289d901d23e4a0eec30d065622d4195806d138a077449f433f89fa002a195c06d00d238f441687c110521ffc41388131f261c3c33f806711ea03ac46688a3112624e47ad88ae861b0c344f04319a05e2332186c8c11396501c40c87ad275a252a0acc155142227e44f384dd00d201b4287882d0f8223345d6830d12a21a5ca6b853302b10c3650a895113ce01a429f8159a946231a0aac159143a0554387867f061a055cb2d8892861b22d4034806701d63ba43b9881323a222ea0aac70f0cfe0c340ab965b0632055448588f929e623820aac06900ce06e407381550ee6204c8e8815b12890c66034806712a21434480430d982a1c3c33f8067127e055c0ad965b11e5073e50d806700d6073c18c8d591aba18242d78d64839f286c186806700d635cc30481ce8633019c2d885b31b5618246b5430d80da019c6d88d5e85eb200479e415982b22872177c5c5223905660ab8158854f244c9f8890e82b319fc385965b02b223844798893054e238c9d691b311990a9e34b94d70a66502447c415980d2019c1778159054e1dca177c0e501d622d2153c8132336271c176866509ce24fa142c1572851099e3648e88842b1a7c0094213a81e06d4ae541f58e2e09242aa91928393093c3108331016e1f0c73095bf057a0204172872103fe0cecabb407b8a62187c9ca8485010601ea0d7ce2d02323ac20cac5291b9906368e48a68814301cc03a80a1014637aa0c5c365125105de052820a82df522c0db415d89a6188ca31408b802e022a0a8c3030f0d02d694a8290814b00c4024408b80520222024c6210b52093402440898dbe082cadf407b80ea44da024c60f2616184a01dd05b210e0dc47b940378396091201acc610dc9003e0bb93cc8017002c38786990d7a00d42e5800f014a0ea42698036807307a49d540358016003c38786990cfe00e41038333006a0a149a392892976584cb2d9476806b0854387800b075200e400780a509a600d453b807b28aa0e4401d4035807239c4088803502dd00ee387800b0752003c1e786990d7a029426991ab02ba39c4088803521b24ffc87f81b680731c3c00583a90d321af433f8039007654ac19f81130b763acc95a403b842a0294005803906fe0e4438783a90092003c1e7803b006a134c1b7846b08aa06dc53b807b04b234947c38db502963e0c3ca4049806a1c3c00586990d7a177c00780a50752134c1e78089042a00e41bf808b022211ac024408b814a002c01c800f0e1e0ea426983cf0d321af433f8019005e022c969815d2cb6155c820889c806b0854387800b07c60ea404492530d321af42ef800f014a134c1e78035007205441bf8049836e29dc6f48d251b96407417a8048806b1c3c00583a9014a003c26983cf016a00d20a8c21507c6494c01c83911bf5036634a82dd1bc9002e0c68089001e02940c581510016297c5408219097a5374819956d1559002e0c682150112003c052800b03160544358867f032a2d845f68101043212f477580d92065065604480a5280e204441c88150e460854007800b0bbe062c1f9853b27de1ac40ca8bb5115a2e620cac089014a501c4088839102a1c8c10a800f0016177c0c583f30a7614cc358870f08d2535c2198b811806113c2448af4831b0854044800f014a002c0c586b1182e2aa41ff93ef0a6614ec5d894d71885062e60a8c3b0d222a8c5bb940705ba040410c8f5482a3029400780890706089443e811302a22a8c61d91e116ed054600780a5099e128c250948502a239c49348089001e029443e811307060894258816f07822a34a6e8a9082df113410a4151842a))) (q (ReplayFast.packedGroup 6 0x286c4f5814c8123226416488a88007015403380210092013c30186090006315404884b101ba14ec48c8de7131503764cc8de712590246304867f00ce36e42b28dbb1aa2058c0b0819f0dca345435a86ab278653a46c3400380420124027860b0c0618244d0867f02d605b40af897b0dca24f4048856522061ad43559107256e286c4f5800281232b0435a8fa080ab01543048055004201a403386030c16024469c8f4912f63d0c49e86491e49024602a802101220374096c2a9059d037606e897b00d2019c69e8d3b0c8e34a206ec06900ce25ec69b806900ce1aec695409180aa182c301802100d202447a3893d1e46191c7a280691e821aec795409180aa182c0108049009e159425e80dd012226644c285370f8e263206ec913125a1f1c29b891c8123019c035830c80ab01a40358a071e3a25ec78c809100aa3c6a048c049004219fc0278a0700d201ac2b28ef702ae05d202ac06900d61ae4788404f80d2019c035898f142a2eb449183bf20d90126010806500d201ac02494f1009e0154a0d94850c0a182478e829d1dee281c034806b0bfe25ec49e8f191e1e15944c782c912450156027804900421c1c33f80550122314403580691e26281c2ff860502ea24f477b8f0f06e224448a9896081230124010804f00aa1bec03580691e3e02440ab860e812301a403585a30b52286c4f58f150b6e410c7834055a9e21a5c33f860918a206c4a718dc8809f012423f941b1f2a06a41b140498e0e008433f8049009e0154010806900da01ac78b82b30122055c453409180da01a40358f17004201548ca81eb1e0607e44d08f0b0c0224f40484055804201a4036806b18a2015478b89a1056a18043038f0b03d624f4781809184523c8202ac02100921c1c33f804f82d605b41f640498d2e19fc036806700d635b469980492836314428c86010c0e4202024c7070d2e019c036806b1ada34cc33f91951b9207dc3e28daf23820eec6638da305b234642788aff1af9008633f806d00ce01ac0248091004205740278d6d1a660154a0d94852b520c8c06e903080ab0124033806d009e02440ae90411b5d013e0ae80210122012433f8067009e02bc05694f1095212941b4812d00aa05249848d150c1619f434c83191436089c18e83e4809f05740108091009219fc0278a07025a07bc34b921128360c8c73d41ef866e281c0f7806700d64bdc6b4825305ae245a129c06b00ce281c0a48d0f1ae245046b584f1026907be15792e8825b0574010948506ca019c024806b1aea0574a428d71004202441258d68809f057401080910092019c3049485009e1a641b28a1b13d6089c02a83e5029207ba027c15d0042024430494850cfe013c7c0805526123454151405582ba52140108091009201a40338d391a7a092c696404f82ba0084304948500920cdc034806700aa14c4ae0804f1a7234f40c28d2d0dd20384172404f866e31c49d3804900ca067c096857d0066013c56341ef863a0c6202ac15d290a0084048804900ce45049788449005e094c0a495a9063204d418e8d1d1b4e3684277805504ee263a02ac06d03de20dc2b38275138228242298054863b04d4033824b1b5613c4690431980ce36746cb8d1309e2279c4fb853713c1094e0ae948500420244024806900ce34e469e824b06ca34b2125c6e9026a285429a8a0882bb0244024806900ce01ac0ae81ab036234cc693860918a2155a0aec09100420124aa0916b0cfe34cc88f93090a3200b433e855900ce01b405784af0956168c1b08a1a80430124010806900ce01ac097917480430124034806700d645d418c93f100420c7cab589168043092c18c802104a6245c1578be6804304cc0248319066e19fc49c861f00423f84861837a804301940999077004214c422f815c8043187c03280211bf10c6604880490cfe0edc18c869729e239ec12783f3063a281a18cc31900920ffc10e956b0e950ffe0248091076e0fce3e18be70c0a59521dbc04900ce01b4035824f1ad90d863c882211abd0c6604880490f860bd60528d548123024c04842e58632260a048c09100920b94098862300da019c035844112da37e48498d6c85cb11046994091866e19fc04882858e0e0a12048c52b00920cdc034806700d60a8417280911a4e570469684151a6601a403384bd088a133c69a42e580d201ac1db4277966628520f3c337051e49a4a734135931627dc1a18970812304d4098852b00920cdc0ec818724d21884a7c4049866e19fc0488707050a0124034806d12fa27f446687bf1056062e71e89d282df0bd48294099a05a093c172832706c207fa04bc7ff0ff9024604382590122025c04c806902de062c0248275131e079c4dc427580d201b4033806b03de1fe47ad83ff1309062e50a818b1381012619b80490102283c032806900d640b431080f1049e19e4172897b2bf23c64193936f22663bdc2b28f1c82df0124043852b02de0fcc043806900d6024c150827708423c64798827504de0accad78716884301a403584bd1382259483687c1111633dc4d84277810e09dc25e841593820d0c4b24277866e19fc034806d00d63cdc78c827704de1824a148f231e8e191c79586b71e890fce4bd887d2b590a86034806b130a258430c8ebc82df021c4dc861901262854363898f00d201ac8c08bac80930fcc36987070092) (q (ReplayFast.packedGroup 6 0x1ac03d40658f360124033806b00ca01ee161892680cb01b4034882513a638f422587b900f607f4032407b80920dbc001854913fa024c02740658f4a520c4aa40498006012435280030d1201563438944809f23344be404990c61ee44c9804f00921c2c12c8ea906660194466897d06b24224127918f25b605b409f404990c6013c001886122361fbc3dc806500da019c4aa8a230d1201ec4be824f0092015419d90ab02b2021c5078f5b13790156376905500a901ee034806b0629012648288630ee2012202ac6252816286a027c9270c36218c3cd82688007013c0aa893500062444033826a809f013c0018926809f0804164806700d60994330915480430804132400380d201b402787730ede466c411818b0042000c47e89cb01d6271c4a5404f80062414024c1dd13a500860aa806900ce01ec0488021130e3ba4075904e804301ec0248157143a00843838091009e19fc0aa806900da399c0dd87730eee466c3ea948312ea0ddc1ba81fd057a0ceca0d896b065e3cec14885130a2215d47804049804200fc048807b00d2019c02487ab0eee0152024c03f12ea3052010c09100f601240aa8999012e008450a40979cce1dcc8cd897513b90246024809102aa266403d8021142a399c3b989dd102603ac8e889f68043013c0248983065e008450e4091807e254403d8155126a24fc73380eb0ee6204c8e8894480f7055400188e70092242c01f8901143a1c1c34b88f30d3a224a027c04f00062412027c04f00d2019c03d803f0122305203dc04900d2019c04889dc809f013c733876f245a2332027c00302aa01a4033807b11cd01260018155009e012447380970c5a258409d898a812f01240aa804f0d8e05bc4c240919dca2332024c06900d6013c0248e670ede48b4836911b0eea1ffc03680671eb626f431691191261012602786c7000601b403380490c5a435447740498006013c471804911f21f04443404f8c42287433f800302aa01a4033804f11ce263c38685271e76258403dc8cd0f7e1ddc7748986809f188450e804f065e283c2939388809f013c4be40559dd23052027c06900d641b43dc8e308093000c0aa806900d6238c83688e68043149c0ab9388800728740aa832b009e015402486970e0e000c4fc89cb0d3a2302001c00300924fc4010806900da1b2403d890d1276024449f407b8006012401093f10d9201ec48a89ab0c3a541a03dc6c9061201a40368e3d104e20ac8cd8875299218641534049809e00840248a1512460b144a840498042013c02a807b1d9a0122048c61d225501ee48e894b00f60b7477c404980ce01ac0248091229224b2024c06900da257c024890c81230d14034806d1fb2492cae4407b92960d14504405580060cc433f828500060084437804f00aa28544918951161a0b24a5a405580aa24b448986c702dd0156036806700d6015430d82c30f3e20047ad87fd13810156033806b0779013e01080030cfe24444c7804f131a21bc4c2861d02ae23b43838999012e414a027c93500422444034806d130e38f4a9c88268093090c4158fd88007000c024802100da01ac1b2804f00aa243c4c18931068a412c164812d20cd01560108049009e01a4033806b00aa24b44af833d077e0c3a02ac0210092013c034806b20da1f04445805512a233dc4a2405580d201ac83687c111161ef43ce83c31246530448c404f80d225844cc898f126a21543e0888b0dde262a001c069000614cc027805512c224d442a92752561015601080030a66013c02a804901220e2a02ac06900d60ea4487404f8042012402a40038092008402a806b0006013c024807b12c20d944988345209901ee0108049009e01ac03d806922a502461a1809a80f701a40358911121e0ea4496404f80920084048807b009e248c29d8918809f0084024809100f6013c5d6853b12e1013e0248021009e0084024809100f614dc034806b06221ef43ff809b131a11048298984813701a403583110f7a1e7403382c280f701a4033806b133224b403d8982812301240108135012214ec0274091925a260c034806b22a501ee1df831080ab019c0358999125a0f044c140038092015401086091342182c001809101ba01ec04d8149143627ac813409ba96e286c869902680f705ac301867f02da1b94305893d02be4fcc35a86a90d6e045c05582510136345433e80db00f63e74150411793424e7c90040dd80421824001809100ce36fc6db864905b2360a048c0030c16180c304849d12f6019c6df8021134224f46c186471b7a1344033814908360f9450d40038c16180c0108609134201540248003012203740ae893d022d057602493910292286c3138a2282931a6486e4117893a182c30489a1022e1a642ea85f109a1045e30593f30c12045c3e38149049627ac18c41179436345430593f3134219fc033838304ae0c84016810f13d6189c0e78999125a257c67a86b10592344483440dd8122000c301802100aa0b640108049009e4fcc33f806701ba045c2b286490c8a35146c2816302c2340208bc06701ba19246c040dd80ce35fc1eb8d9a8123000c30586030042182402a80490cfe05ac0b6816502be25ec372804f127a02440af80dd0d6a2b0206ecf970c923da2048c6030c16182449e89a10aca4bac06e8f691eca3bac08b809081bb1ad435c86ab256e) (ReplayFast.packedGroup 6 0xe5cb2786690cd602fa0fcc1f7059e0204043808900f6026c36f81f905a902fe37e84a7017d0b5605282d4859f07dc1ac809b030614c4167817d05ea010216ac44300650b3e0fb809b06b2060c29895a903f339c40204183866a39447504089866a01c4014801700de02240c1407ba62a4f540fb403783ee0cd434f870b114a074401b82cf00f61e242a793151d760e7a03dc69f03ee00dc167873d03a22294385857700f607e438082bb1a9507e60fb88a5006e1cf42bb869f059e026c38581d100f6375c04080870a5e0cd433481f900810b3e1ae8ec0806f07dc4529261006e0b3c1ad92cf2a8a1e22167c69f1d8207da01bc70b06ba4ad401b41f781361b9c0fb83fd058b0014161c6c905833a04153426387fa001436482a683ef1c2c131833328a6026c8c881f71dea0a9a15ac0cb1eb10ace199838507224f6c04b8d8e829f1c2c1ac8989029e424a154c0cb0d45098e0fb8ef500ae1a9443285ef0552026c5b9826315f50aa6a3887ed28f651aa054c0a9262907de6d981f70c4210ea0fbc09b0b720d646d98fb3134902a62a88d4a813707dc150809b01523a0415983330aaa154c38585290c464f8c8c193150d4a218c3d282a903fa4c3497c937a856707dc04d8e810d4a218c3d282a91f5e1fb44ba946a8553490c9b38b34854f032c74441f78a560cd405485550aa607dc385862127c6460cb2792f90dfd07de05481f724c10a8e23f818101c2517a0fbc52b066a15542a9803f0e1607dc994863724be02c2054c0a90546383438592f91a961c0c33991292c9d0a8e2228a211de502a6385809b05461c041ae80a905410a8e3398ee7054315240fe8299aa060a469b3861916ad026e1ac95c3065a1a7c181809b19d90a1634d95fa84ff1a7c3c540ed81da41ca13bc1a32ad5034e0698aef135a2b8a13acc1509ae28ec4f491c884df14eca1742698f262572132c34505ba1f5c3d6872706e63924a4142578c5e1a6c38291870a661ed460a42538d2a04043d7881b235e546c27a418f8a6a46c204ec18f05320b043c0809c84a3186c57b400380065772125c0030b39090e0018832813b000c04e4229858e0b2c58441f98b0e225c9a89330801f09bc00741f7ad02215a035c619097a01aa0f9ce5f092507be110822703e635320eed3f91881073e15b82ab073107265e783dc824f2ca409392092815071e2f684bf058e3c9a0e1c5370a7e2da20d8c6bb1d6906961f4910483432a7c0308004833f39542fb4195801653820a7d3c9038d041e34b958c8167304457380eb1f35001661c8107000a053c02b80b32ab22f1c0ca86cd232222ac5b98c350bc251c43e881fd065207242a441958342067c5d38bc71822308475c819515cd06864ff8709065e0684311903d099219bc3348c1129be30848658ae71cfa0d448908f2e83432fec30c8e5516e630d42f08cfc8167053c5e38c31034202cc5fd861911562dcc61a85e1072a39fca3840b383420ca44558b7303fa02cc61a41a1a3222e9c608947b15ce06540cfcbfb0c3237cc5b94195acfe2dca0a7c067174e17ac0a781fd16e61a2499386a101c2218c3dc804101aa0596608947b15cd053e0b2924280cf0d643e4835900ce22ac13f40059872001461b41079872001461b8b1d0bd60804a388b72800b015c0028c11153e0dbc38386970d3a068461840d9986a559c618400580ae2a7c06c84f9000a2f1a06cc69701b22f1460a8c1f27de2dc45d686950202535c299810681b3308460887070d2e501c9f7880f10221ebc41c8bc7032a435c06c94d727320d641968533035606941cf940923b24b6c0a7826d2cde2af206ccb3101b22ea20cac00b0d2e17c435d956d10a20004b238b30831752745b8417588ca104c0b78add293a28e20b7ca8916be2b4c2448c0482d755b40774165aab24f2a0b0c3312b21057e25f950512421f520aec0e929610566a9980f482af03a460c41558bda06da0a4c4172bdd04fe0748316826b04d416683330e1e226c20b85a10ce2462caf7835304fa078209ac3330e1e226c20b8962825b1a6c34b8c410ce20bfc07789f113a215b208bc69b00d10376075888d23a22ce4837881881b719d4757409b813619a40ca804103fa1a5c34d86810cea3dd47579503128e4bca04dc09b0e1619a442b9260813700fc34b870b0d3619a442b8411040e597c7ba85f51926210461e8b2318021c8c16a4097812e1c2c34d8417073a1a5c2fa8f7525224fd204bc097007e1a6c34b85f516fe2df42f39620812f1c2c34d8417073a1a5c34092911eea17d49fa8b7f14be2dcc9288b60812330ec10c8b7680f70d6438183e9038d01b6622803f187901ae3d38d4927ca213c11b865280d35964620406786b20cd4385824f1da62f9c19381ab2c9d015612785a3024e3b2cabb404f8c32070a024c27123e620e47a840218dc211e488793bf030d000e0108003009e218c2f59115249a257a010c0490006013c43189cd14360154033806b11560b2c88a86a5121a19740104055809e218c0018055222a24c202ac04f10c61ec4001804900d6015434495e30f6e08c43504055809e218c001806900aa1a82034c5eb0005019619491d2809f274c032807b104a01a40368e3d012227f431687b9009d02460368069104a38f43dc877100920dbc03389b5119a3ba44b2809311dd01ee3cd804900ce))))) (q (q (q (ReplayFast.packedGroup 6 0x219c106409985c63a5200ac015017e020e198814b006e1a7c12c8621049e22ac03d874b051e4f1c2fa85eb05fe41246c98d09000101ee198806f01020264099812f03fd005605f83370c42034403d92a50a56597400a8037008a020c22380ed021a0a640fe828f01ba0204b2780332252498c0fd410d8c424a94382860f2bf219dc0649129265903b631092a50a561824124824d0e0a51e41b181a9034621ea041c6210a5659742919587026219dcb27860c80f7026c0688e810d4a21ac41a8533002a218c0768569036a1e942a985550a56011403d862f0106473437f894f0dae0a8a041c62f2782502c4ad93792ce2253203dc09b01a23a04352886b106a14cc00a886301da15a40da85530aaa14ac0a5807b0106593c038806f00ea571c88793fc80f701cc03d80b081db2eb4b248d488107026c0688e810d4a21ac41a88630f4a14cc2958569036a02fc19b86210546184203dce810d4a218c3d28249161e517c03d8d4901c22cd46e98bad173e4eb4076401581360344022861f088213840868553002a183430886770cf219ac03988b90106247c2688282802b154c2aa8637016200540388cfa821b14acb2e91a51f5a593a068c0bf232204342ef80cb10e621d47448823102e1a2477a8b6116e603444d2410d817e464401b86211eb21a9c431886d0fae04340a1812d16e618641388b5682872f1c1389644825b1ee43d28337135e0a440fe935525e504363d28bc116c218644d78bec81c7186c58a40dd866e07d4145409b808a026c06e80e30e1214bc1cb80371caa1a7c182935881c71c242978397006e395434f830503aa58a41ed8c6e81bb00fc02282c301ba2c7401b803f2ab21a8438489bb178d037601f86e70bd2001205fc0370429026e01f86e71d02098c74083670bd2032c274809b0e1200fc01b80450dce556400285e90d42218c3d280bf01ba26ec9338ab281bb43ec5a040bf807e1b9c00285e901361c2401b8045178226ec589409b806e1a7c72a95c51eea00fc77a82dd01661b241544045808a037401f8681013602fc8c882a6813719a402280e301ba00dc04d8709007e1a040868c2116322dac5e186c905ba04b457080cb2b6904b649c8ba31d124d9c13091a6821b19a4022803f0e12026c06e80e328f60434364919112722b9a086c0dd0207032c79f40e381ba011438486810cd2038c05f80db0a9207f44a08dde81c7037404d8045007e1a0435288631022219458786e70e361b245fd92a70009037634b8b7f0136037434b949d1555037634b8c2a81371a5c04d8c1881b714bc1cb409b808a1c2401f86810cd2026c352886310ca1e945b08c112906475c0fe9609012a0e5c2a4409b806e2d845e086810d4a4d9c839886310da1ee43eb809b173e02fca35409b9e720cf4a4c8ad502062c52022c69b0d02026c01b80dd182a2f04352886310c221ac3d288250f5e206c41a8b61182e30244e39483008a038c06d8c110a6a5464a9b927f091a1374259810d0b6a578a071c09b006e03743408bc10d36305c35288630f4a2d84a4181fd0a92052c5f689c701c221ac41a8865182a17845368619292a3d8c6a480ed1821037604d86810d361a9443187a510ca04b407186191a92054461d8b77175a17844ba9495028606fc06e4151813604b407186190d02099c04d947b0d021a94431812d01c618646a4815118422e8c0df8ae082a3026ca3d86810d4a218c09680e30c32352440886e71d5a4744a8780e1000a05440768b35037e2afa0a8c69b1ba606fc90940ed90d620d4ae581b508ba14cc25e88690e46218c3d2864f2cae520c0a19113057a07f4a07871715f9038e01b86810d361a9443687d710c2218c3d28b5717fe2ff45fb8bbf12ea03b44e387250286038c0a88bfb037e56ec5cc4151891a14d43da824a82871524a368abe825b026c06d869b0d021a9443280cb23ae30d42f080dd81361a5c34086e7000a0ff427d85f319c9036e33886730f8e1bd477340bf8ce219d475786f71dc5026e34b8c1901361a5c34d8c4116fe5964591812d06b2036a04dc6970d3631045bf8c2b187a03745d98af30136300436586e70bca596473794430eb25394a9d8b230a661e9c00282bd03fa1c5a04dc69717662dfc34d8c410cd214c4b2c8b231b9a59fc5e94097879e022e0d8834c80f735245cc407980f21a6c385862f0dfe0e041be835926ee0f7c2d195db043e26a203cc07900f6026c7ba808b246200dc62080ef16fd022e0a180370e160e6c66880bf012e078c0458d8e828700dc19980bf840e050a04dc0790be901ee18180798e161a5cb03807906b25524b2786fe80f301ecb03807880f7002c33f870b18a25214ab6939d070215ec8c585f7141a0ff403d91790296480400082071ce2096494f9269045e35dc0d7887880f731442c1835b2c0e02c201bc70b03ee0cd401b81cb06ba4a341ce4037806e07dc19a869f0e1601ec2989329297236a203dd261006f00dc310807b06b6026c33886f72436183204dc621006e01ec1ac82bb0d3e4f8c0a840978722025a01bc03700f5022638084af0dfd01ee0fb809b0e16188403d8089048a18ec98a863508861bfc179870280f71a7c18181f70c420cd4385839b059a0acc02095bf0a6202fc0584037806e1a7c1ac807b273a0e046a1964f09fe55ba03dc1f70e16022403d81f9017f) (ReplayFast.packedGroup 6 0x2c27c816f07fa0014363817516ce307c56e8a9305ba056c7018d0d294e1eac22c8043102e2164273873909b6011a069c00b09f20ff40698004826304c454e40d381a6050c0ba816f293e06cc1008af88287307c56e8c0515260574a1a40d38dce1b1c60380d3154204c45b3809f162d04c6083818a82471b1cabc41038206422c56541158b5200b412a82e301320e84a3441038bd600549938a430bd61a24350826510d903e61f58af2806b28ec60a402982a2040c09180350262050c36c80290dba081ca5d801b051a46ac73885ab0cfe51cc11d822f194e32b40008c970bf603e41f1830718be047408c8ca918fa31ac211841d070204546508ca3193e32ac245820f033a536a07cc3fd195a16ac07c8ca1287a1cac3f0820f1946170c3248cae81f32b64a228f331946329404392bf01f21fa462f8733283d05460918035005219fc0a8820703d64a2412c820b00a6054c65e8c99189a32e411983410816330492281b71976107465f415382a207ac1058053040e09649448103024600d433f823b045e329c6258ca1195a0d042fd9245194619242e1841d19cd05460918131826208d40a841318052054c6414103824600a433f85f51eea040a091c0290cfe057c2fa8f75044e330409880290dba1b640f4812282bf057c0d381a3028600d4103819f0b8a04c20cfc207033d069e0a1815f006a172c2e88ce10c9233a20d1c14302be00d40d18cdb19ba17143248cde8347050c0af803503461714a5f81b708524bb409841a384b2050c2d580350346069c0d68cd9041e1f8c39b8341046a314c01c8c94835b19240a141a78cfe0c0c66441a3a5da067e0cf82351919067e32482351929050e01481431969057e014823b006a32f420781b70bbe191466185d1085200a497682391905056624e84a30c19054e1158c9882a308bc6404131846a3242091d4bb040d040e660822f195900d60a180348173127c039d1ab22ed00d633f803519a217ec2128cca806b00a411d8cb4805300a433f945919c600a433f8d7a805300d400b8073005201bc77093d2806b00d405c883f0722048a05cc0350262040c0a5867f24fa0c1c0ec92e519a602e4627902b26e608ac097d263000102e633f83071996158c1fe841d084a108c2bd9563199202e466241038cfe0e440a840358cfe0c0c33f8c47006a2aac0818a96806b00d40a940cd860650da01acc7f0db61b7436886d9025e04740d38035019a05620a8c1d12be904c60988143033d04c6098927d02a20e440e5812282a304c493e867f15561b743688143073a06b409741438cfe0c0a098c67f1556050cb2f813101620b5c0a8830302a7054c63f41518cfe2aac36d866b0cd21b7436886d9072233447ba8c1907e203a42ec8035260e07c20a1c67f15561b6c36e86d10db204c416b81430722321460c8e7102a1050e098867f15561b6c36e80b103464974738926917b2043c0a18a4102bd068e36d86d10cfe32446478f7509fe0fc4b3094a4833f17ac668412f825e31ba0afc11b18b5054e36d86dd0da21b6408e811b006a47d463741238db61b7436886d901ea048a0a8d26901d200d20a1cdc318ad04c633586d92b5504be08d8c7e825b189c5c041239b8600d2086c52b0c46021c21e83cb0905041e07393fa809314dc02440dd837a0574a2b40d18b561062059c61b298d026e0a98fd680c31aec9d28e5c80af026c00a8c1900c22c5405980572ace305cb2c8b6080c32d8404d8015183201140308bc10596034402b9567182e03b47fb833b173e27d47db8e2081a3026c00a8c19008a0184acd83fd033d018604d80151832002c27c8a8b00c2015a04dc09b01670184545409b80ae2d8404d8c170432005460c956d01ba1c1c02285e515160bf400586bb075a302204dcb61182a005460c87070cfe01142f881071812026c56a80b3013e2c5489a8bed0c3203445cf806b1a920434323964a81a3005460c87070be2041c02294d70a660342086c6191e7a210441a8723276d037600a8c192316043406e85f100ad03765458c15008a0ff406e8b9f10a22f04165815e821b2d8400a8c1902d6305a076c693248e46f48d640dd982a015c36580dd038e2c5206eca8b0d9612fc00a8c190e0e19fc06e8533290a18945b080ed15aa44d40358bec81db343441d81c081bb1b2c00a8c190ace39bc41c8bed0f4a48446e191c881a3005460c8c15151603445cf86cb1cde2fb42798b1524222b546e192d723b103466048a8b002a3064383867f182a026c56a893916c229b45f683ab236102ce05986c90cfe1c3c32f869729ae14cc1968c15151630445b08857181229b48d840b38d962e7a04dca8b09122d8200ac0b3002a026c01b80d1182a2f0456a8c170bce1a1416591c281a300dc34f801501660bfca3d8abf15e22b2c69182190bce495c0778ac508ce2ad2059c0152b8a037401b80150136034402b868926ce0b7435281fd10c615243d289c3021a03b42f480b30d920a6c58f410d978225d456540ed802a034402b86890d4a21b43eb88630f4a03741ba833b04ae49e44ba8ab481bb005431785a301a2015c31088ab0ada4c5c11f84310bd21a9c43187a50f7220946ef945f03fa0ba42a489c30166037483c83130676048ca12853308b62b5206ed2e11659034600a82a107fa1b9c4e182c480eb01cc03a9382817f)) (q (ReplayFast.packedGroup 6 0x25c0c640a3832a15dca428625096213e40db87a90e4617b432a407f802e01fa04bc14f2b3501fe5268b1900ae527457d4073832a15dca4284f9002e1aec9d2807300fd02262519413202901fe0db81f52bd2065caaf4073832a15dc35d84f9002e01fc7a583d5032a1aec2bb948509f2006c039407fa90a00c4a97807383ea0bbc9004017802e0652029cf79084e06da00bc05309f215dca4284a3099a014c2bb80170b121604386818b00fe1a5c27c803f04ae022405c8072811316041e790e50496078c173407f866e2f62039c1e3028a01fa029c01709f2014cae98cef00e5014e00b84f9036e1c34029818b0a5a025a029c017007e1a5c12b84f9036e022c1e7805321ca14b43118480802f07741d7801700160b5a00bc1dd002e15c44c886df0dc656fc1d786971a9649f40584017802e1a5c38680a3015a153c04481a504e21654b3183372841005e27c81b7075e02a400b802b22ee09fc1e884cd011509fe0fb82d681530ebc34b80b1015249f203fc0f51f8613e40db8d2f238201fc13f86bb1b86557a03fc07f036d09c67ca94850d2e3884386817309f209c4058829d07ea235a138d4850d2e388438680ad204259820eec19504e214b42c081dd09f206dc34b870d2aa2025a0eec2710b0213e4297852d007e1c3467781dc84ff03d401f80051bb629a46e18a8f1baa2a1a138c1950d2e1c3413881e303ee566c35d8a6b240109c60ca89f509f200fc34b870d05160f4c14685950a9e07761e781b70d2e022c0ee827104a907760db808b2ba61a5c0ee827f04161aec2e5920084ff1a5c13f85c31ace3e92146c07903a50a2e27c85772a5a1332141c4f9036e1a5c38683d304fe33bc31c80b118a2576c1af82fd04aa3ad213fc1b70bee55441a64271865e48fa059c0b314e1099e0be90e508c1098e07491b8805300a473c426180524a7a12ec0291ed5095e014961284ab00a42c8424b80524e6a122c0290561090e014965a848300a470d421f8052590210ac0290b8d083e0149428841b00a4ad9420b8052439a0ffc02906f107ee014919683f300a442b41f7805237320fac029048107ae014893883c700a47da41dd805231220ecc02913f507560148a64838f00a499041c18052405a0dfc0291d5506ee01483b2836700a48ef41b1805244d20d6c0291205069e014958e834700a4a9a41a18052225a0cfc0292541067601489b6824b00a4092419b80524ea20c5c02926a105d6014917c82e700a4372416f805219f20b2c6951a15057e5d68b77256230fa0adc10320822afc5bb8b6b168a06ec8af415396fe30f461587d315e50426378800481db127c26840e38a52001202ccbf9150604045ac4037806e005406d88610f5e218c3d2805901c652a45b08bb91781038e06d886d14be09945384059802a042201bc059006e0424363868301c6583474440e3806e036c431901f02ba038a06dcf8f2bed02d661680959e6a2e8a02cc0590d3e35ec2fd850304fd016602c8083805255d202cc0290e220ccc01b81b70c420f6470d852d012a00140fe80590d06020c56a91db159d020e014871106660f6404a81fd0d3e47fc5b08d7b28e1016657a8c1b02e6300a021c0b5006500160028059178d001607680290106001402181b701b6296c5448a932a1e20643d694c92aea292a06dc005011d020e06d80831402010a0a8ceb5036d03b6041800b000a13f206dc00514fa06da002c3fd000a01640418bc71842002c27c8a9f18623044a798b7281ab178c0db405980b203545af4059953e01640d08345182227549d640d580b2186c54f80e903421b1caa5405981aa036c0d0805916e1036e06a81a1153e01645af91c716cd035606a8b170342035457c834505ba2a7c8d787b113922c4a06ac02901061c3406d804280b3035454f83450d8e06f48df83b50f9a446c9a0864100b103561a28c15153a52749d680e90f461e9412e911b0f9e4d04659837306ea0a940c8849b0182090a041c0d500262dcc61b911510da1f5c06a8bc7010656ec5d3408380862dcc06a8bc7186e020c1328c3881ab03545b98b1d186e00dc61c86830d4a218c3d294c881ab03545d38b73186e00dc61c86830d4a218c3d2804328da59ba06acc37006e30e406a8b1d040233e206acc37006e30e42f58c37008649348ea958510c603840fe87b901aa173c6a440d98662072c98d40c58c4a189c0ee4047897606da021cb73008606840238294808706840218b4105ba2b2402386c72b6a2f02023c0470c362c72023c165008e03143868c36818b011c06281430b9d03160218bc702ca03645d5816515d203148e487ab1846205c8e88c1281b3011c2b1804315ce2dcc5d3833d18421a5407680d9186a1a6472a8c3920fa374475940ed96e60cf407640479862010c5e3804715ce2dcc0dd81510f4a25d460841518f9e20e41ba833b068a30e4002941b097e15aa023cae702a2011c5ba415182a2010c081415180862b9c5e48c330596477460941438052066a098c15d1071034e02288508087010c0b28ae9018a2dd4609949f184503160758c12808f51ec5af4043808630445b9949d153d010e02181a10d8e2d9c6028a932a7a186c30c8b17018a2fca021c33f00160ff427c800502ea05bc021804702622b92023c4d709ce204441c880f22361b1c29d929d28ba4312021c0d304b2) (q (ReplayFast.packedGroup 6 0x2e613983370a9102ce19783a5049e0702054c86b106a218488d8863104a00148208509086232c4312945b187e117460140758b4601d4055824927b1028e31081990511025e27b94c28067043412684e10065024e264852d087e4ae203dc243000901c628f800480df2df45e88265188501b6a7a8ab480d34b2491b871c80c30f140db404da8e22e02024c4f9001500fe0308b7f00922c8cb07803f188a1b1ca834049985601245e9803f188a1b1c5bf82dd009a01a4015808300f501a60028621049e00fc622868d187a01a4312861108623b8c2cd834880d3137494e938d110a048441285ad01e1013601f806e809301241b78012809300fc6228071007e3114615868d00da3bfc8da888511161e943eb8373057a012405b81fd29062dfa024c03f00da0dbc6228bb3170a0b7c6158eff0d1a43c48da82bd110a222c3d287b920fa490c6078af303fa08fc12d88d3164500fe555804915e603945bf8153007e01a48b780048093013455582df009200144998c18809b01345d9407b95e6510cada8c1880df2aac0248af3183201ec62286c70e9230aa036c06d1889012602480a900c10126024806d17a5012603783350e2207e403780490166025a037c06f0093024c030852b03ee31140418c3d00922aaa049caab2886287c60c80e900e6024a037cc3d00de2aaa034caab183201a4051807bac1e18b4a21406995e6185c555800500f62eccb079443065e3b7c29681c717a601a4622407b98322bcc0728a8e80c32ecc03091c900f61eaa059c08328862c8c5bf94c92336362c054c04d1889025e5d984f316450226a07800480f7205cb1b406f9832158c044807b15e606e4073960f012e311403780f503b63174aa64097812e3062037c06f0125028e5d993ef1855025e0838c2a80f73064b07807b1766022e36580e927ad01ee044856300f60422044cc190822022462280e901160134049d2d51765022e60c8b2301d21044600820315e5022604486c71cde3002044c53b185501ee0268c450a6e3064b07807b1802187c90a407b897a098a039c1370a56093c04992db26c64b9a024c1eb0a62287c0248087000a036409b80f328ea02c41c484390a71012660c835500922bca037cb7f0e160cb4b0781eb15e607e460c800501d645ba034c36f0a0a052c0348bb3065e188c1278115018a01c4a698b6d285901b6036836f002601bc038c34516fd01be36392470fae55fc3168c0080db0dbc5d98b4900da0dbc5a4924680db1b2c3e687d72236560462085a300da1104a2186ce80db30ac34686ed0c4a250c36740698dce0c2407c406182ae2aaa026c6e700d22c8c0268bd300c2001401f86f1289601b46008b7f00de1f3c3ea87a5106a271c070821280df0b242958137066249e41b981b5067621ecaae406180d22c8c0268bd318560cc436480610daa1c2430d8c3d0d9e21d429a87d7102e20ac2859279024206d40c080e12c6d01a650f88ab00f64224620828704be2dfa030c6c9009a2f4c4df804d17a630ac0f58c010c3a1b2419893370ff6208c3e7927900c206d4106852f00d214cc28581212a1a0602034ce210cea0c02030cc2b29ca30f2026cb7f022e1c2c5bf83590dfe18bc034402b8c4614b40ce40218b7e17240b74017832a13e40db806f0042022c015819500c213e400b9365006200741dc804d0d2e08147d28ea703663142026c19500c213e49b2801d00624da401580170d76172cadc402b80420184037819509f206dc045804d00564d92026c3af011100860ca802109f20f3a010c19500c215ec2a7806f09f2005c4588097075e00840268799063601cc8b186e12c7a06dc17e807080e701340108097032a01bc27c88b1002e1a5c386819b106252ac1ad8338809b065403784f900c215c40db861f009a11ea010c19500de13e445880610ae20084141404da2da022a010c697032a018427c85710af600840b08073009a06ec1ea4073832a01842bd85710042058403784f9007e01ca04bc19500de13e4458808980c2153ca7d40739bf20ec4743826680e303d46e18e5c80c30654a42869700de13e40db870d00e233ac1e7852d0b2a01ccacd907b00c201fe0f58dc280e701bc3868071032a13e41e7852d0b2a22c434b8e2102560e044ce4071832a521403784f9036e01c435d93a51d6901c60ca94850d2e01bc27c81b72b36535c04584ad04a901be038803f00de06549f0916501ea15dca4284a30d2e38842c0858909f20cc40b08105064617f40b74071807e01bc0ca93e122ca13e42bb94850d2e1c34038867903aa03d425185770b02162403980cf0c0a01fc370810480ff16040d0817909061332039c0f51c4200fc1a381c5221e18140c18483145101c60d3816f01ee006c173406f80fe01cc0ca8577290a128c7ca86971c42162427c81b7002e0224038806f264a11d498f816104aa2934a1b86bb1bb60824206811d02fd01fe0ca80970d2e15dca4284a300e601fc17e918b0bbe00fc00286c90165025e34b81950aee5214251807300fe3e547108589011201c4037931f05fa50da038c17d043a01c496740898516065203fc8a51a9501ce34b81950aee38842c484f9036e01cc995807f011217b46ed4089832a1a5c2bb948509461894258803f000a1b2404488951bce352c5194089832a005c34b85771c4252140448f950146) (ReplayFast.packedGroup 6 0x4fc5e180dd181104fe0ab8bc1027e2f520abc2cb037a23647d4853b0f9e057404340a7982a30945e593ef043652240ae80a7175a585c16d87cf2311054e5528aaf0a7630a2095c12b2b322a9a095c53f0255053e1658a74825b50ac5be8b57025a079209ec33b213e284c374813c828b30a45bc853b170504f676390a91a9e3652054d51f24c63f1a018c0132a3e3f1c92d8e77055600c434c80a9024904de15f95f0825714dc54a4123822a1cea08cd66b2161045e84d80cf2145045605591ce81b70ccc31195bf01610286050861f01b6028c33b91f6821b038c0fb41098c92030a083d4bb03d2560a082c0c901964252081c0651c7103e684280cf210d03ce84c80cf214103c63eb9504819b15146f540c589ba063a052c09d01320292060d54b0cbe496205ec097033902361158e088037006c7224065819e38ea00dc01b1c7247940628e3a8037030405e8e3f1fce38ea00acdc301c20054041871103a214bc19a8c750b2a3fc40fd800708ea0234864801b0026012435d82d1288e3e9200ac0e103a214bc19a818100ca03c497580cd002903c619a81d118ea14bc3888007009214bc07881d1114a44cc041871106fe1aec35982071f4a48c40d982b7041619dc12e921c80cb038407881d10a5e0cd40c080830e2210d41cf92eb05a60aac1578ec10d761acc02485a526d2081c03281550d7615dc0288feb01963f92078cc75203614bc0e8800b066a06040d5808301e213240468019021e436400a40f198ea406c388852f03a241fc266847503f5001e1d181730502001a073c53b068a0a7a06fc50129fa1afa06dc0e30142029206cc3fd0791018e1fe8062819f100c0db40cb880a06da064c40b036d017e02f81b6818b101c0db40c1881206da05ec401036d02e620681b6816f12fc0db40b587c206da059c5050ac102a628284e2800b148400240a58a460012051c525000902862208004813b04dc00240998a56001204bc5270009025615b81ee8023100c0084093870a09da043c0571835004608c8010810b03d483a4075843e590a026c3330c42093c05b93b32cde013474994ee80e73dcc35d8f8a80df08240db40659ebe376c08e82391b8d013e13a8ade808314dc333403f81be1d92009c013007d00565558013802a004c7e482c08027005402780130d3e01942fa806d00de0b64103804f008207ac1c995ee80df004c027806d0d3e17d4032820706063bf2036c9f1044648c48864065849e1884027814b00261a7c7ba85f5014201cc61788690f1a0194b37806d122e03240bb406d83fa093c12c82bd059a09ec11e967b06fe381482440658d3e004c7ba8c2f10da17d4310804f066207cc17f806f117a04b45a290c125ca340a027c01500261a7c96886c71eea0ad2025c0c10139010e8cc8ae0806f520c921819280670b1c1658b048027004c01980c48027005474080131f920a9a009c0330d3e004c025861f00860cb400a85a311ee00da025c01529a20b02021c52d03b100de019801500da2fac9684033a7260054019832f042e1894021862d006e3b7c8208055171e4b4201bc5a32726005401982170c66010c1d2843f0c5a0cbc01b806506d639c433d867505c648944c08245010a165c0ad40438066085c31985a3065e093c02191eb1d0200549c991ab2ce601cc02581031702048c5ab404ba726168c8d59673049e085c1d293b3065e1884026874b2976012c0f68099267a02cc28a81ff0b82258a026c32f262a4b9c09e8326808701040514033802a00dc01980430056036c4358835009a218488d815f0ace12c4434872310c620942f580cb009e0014b0e8431017a0d443128d79176a30b447d8af4809f4e4c1238a26809b005401b8033008600ac06d88690e464e4c8208a270bd6032c1234043802a00cc19986210082010c120804f0bd607f40268621066609040fe80750a7651c45bb407583fa51c45b5404f9d02013c03a88810bd61a844358835010e0d2c22e8b56810f11745cc40758bd62654a3f404f9806544461f4043802a3f2402185eb148e408a021ce81000a18842d18043009e01d429f85eb0d4235e44318625104a025a03acba315c250cc401404f800a010c01980150106410404a8033010600140218e81002a18842d184dd009e17ac5d6891b0d41013e310834b009d010e74080330c42168c59a8b5716d6186435284dd05c2246c55f808316ed00ce00a80430066029403a8b8b01ce3a0400286210b4615b4306823f086245042eb85df0d42218c3dc88252c3a021c29f80d916d5021e43687d7176a2f54add8b8080eb168c4f8920f0c6615b2027c0050172410405a80db09ba02a2021c033002a00dc34f804f03621c4c19b808700ea075c9c98621010a3cbc049924128ea0b5c0678042809f00145c58103166a2e0455f942316d500ce9c980370b46013c1d08f670066289a027c0151716013c073c62519122f542f58a470ca103665e19111174502e672c8b80809f005406c86730172040c8538b351702013c5ab40b98b46188430684450ada02e4124801527261a7c10787cb0e2503662d186210c1a11142b689f1017209249d3801506ca2e2c9c980370baa177489885df08363a04350886d0fae036429380e71e5e12e428b821528020b9a073d247214d036605c869f0e26083cab4826d0a91031634f92610025)))) (q (q (ReplayFast.packedGroup 6 0x1660099159004a1c3c00381d103d6003c19a868f007e14cc29b807b013202740028d6f014900fe94881b50ad247b441b833b223648d401f90b11d86010625e8058807f048cb358099013a0c9433d80a2804b001c0e881b5004a189403486c7007e31cc30c8c15175a1fec442838f0116297201fc069004a189401f800703a206d4009870f008230545d68a7f012a04fc045404180261c3c048807114d2010452a409180261c3c5ca8b5100831a3c1a58041027e192a038c0130d8e1c3c0748bdb027e552a034c0690026001c0e881b501210096009800703a206d40128071012329a455386cb18e628045424081a55a2cea038c02500d3004c3878fc91702021ca98813f2a790096009870f066a02048ac84170002001c9488071001e0094a3783e30c550096009802500e2001c00580810e1e0cd48ac8417013601a40009291084610740488e7124d202c40498109035d02c600980070e1e098412c800f03a20cd41cd8ddd04fa05fcb35813d1de10246009870f066a105c00080070bbe48041c2951f0026001c0e881b5066a1c3c048812d097a03441a58b9a8137001c0e88335040e48041c282d3022a026a034c0130e1e0cd40409159082e001c00580710a6205cc8bd820700d2480497e83850137026c1f38faf023e51aa040c08f00e3004c00381d1036a02040588aa314be4564a49807081632a8c05b944c8103004c500943e80e3004c534870f18522a1c54d80bf008204fa012c0130b4219c444d8025044e01c461480810162033452c808b165d033616e80bf15362e940748ab0817f1b1c3fd953d110a276c53440818d0219c46068b5d173a02c41a5917080e3004c44d8025044e08442d08671000e07440da8071182a2e8404080b129261fec5b287b105ba0592040c00703a20cd4058817880e3004c012813500e202049f78013000e1684338889b044e4a440e8861513d6048c7638627155902c630b860e8103004c00381d1066a1c3c5348bad023e2cec128922280e3004c44d800703a20cd40388a69023e2cda038c0130d964fbc500815a804b004c09a800f000e002c387808100f601c4012806925f901c60098099000e168494886731136003c0e8853300e227ac0a68c2902a6051476381011d7e19147624081801e001c0e8966b004a04ac0408bad0a6e4b0a040c2df0102025429b89331819025607d8a8f1829020629a93ef1829009685e90b10c8a42fa007c013066a001c0e8870f007e133c251849d0706002c0078425026a16840128163230619c48c582d300d20e6c18f8614807f280400940258026002c00784250b4219c401286df0a62001c0e88159099d0096009800b001e10942d0800703a2456419a870f23060094267817308ea06149b080bf02910096009800b001e10942d083350e1e460c3388675015e1274251803f064a00940c29361026a252201fc0130016003c212918b22b2001c0e58093012a258a012c013001e002c212918b066a1c3c91b839b050201a2007c013000e074419f40078026001c005800f010613f2007c00f0025008e58d9098800f004c003800f866a1c3c1ce91f10745001e0098025066a1c3c00780071d41003e0099159001e55b40118aa901de297a011c013001e0cd49f5870f001604d435789a929e2034cb1486df0846060c1ce833b286e046c070817b1b120f8c009828f047e264496e853316562e54a048b96801f003c0098049013259ac00583350e1e04d42128423083a09648ac839d26c24a4c0bd90430046000401f83e3016100fe00980492cd6002c08d881f0aca4e2a007c0130dbe0cd438783a3004a4fac8ac839d055a05f4007808103c24cac01f40b1acd604ac20f40258026456402483350e1e0e740a5800b25d602c4069809d063e59ac012825900da04d4000841d08461094066816d02d2008ca1b92390256411c6c880bb069d03360098847004b004c3878335073a02c418f809d01a645640c183a3055a033436f8024819b07842d392c9019900960098183066a1c3c1d180b101a6012404e966b02664bac9648007099e061c9f095950a8a36345408207004a055c40f40b18026002c0c5918b084645643878335073a0e8c156956d27d606a40d292eb0242060c16980b129e2063c0ba816d02d23634a1b8a8301de29520c7c01303061c3c19a839d06760e8c36f8281030e363407095ff14d22cac5ca811f172d062e009870f066a0e7491d83a28307004c19a870f073a0e8c156817305a505fe009870f00f505e6009870f182a488c548411b8bbe109408d41778026108c212928682e7004c38781b082bf02dc29a8691016a5044814415da7ca2284962414194a20864209411b80264514a6586bb02363bb2092c01303fe067ca40943122f60e3407a812502ba05045d68a69037237d20a0c15d01ea0504103823b2b11050671389f11c6a38bc71482390616381c6f18e1f25520502092c12502bb28c4365815c824b057c07a82dd138e1e8c3d7812515a228d40b282111c4d049600989c70f56205c3d187af05ba03d400586b30cb6139c26a84d71586389c1088125035a0bdcaed834b15c5057e55c8ab7111a2aea0aec413145a4d4ca83415b82a62a947378a8282af051c29b9232823f004c34a810105ba1c3c07489c90ebe1ec408f8e6505f104fe30b807a814f029c00985df2316) (q (ReplayFast.packedGroup 6 0x3e007800c803703a4b06800f82e6370a006d54b0c3600340078afb0026185c00580030d761c3c1b6807b161e038c092400f8026186430b9431001e0db40718a810026185ca188619001e0db4071949d2865003e0018b5701c62a3c47588190f5a0bb417882db03fa2cd459e8eae801b004c30c86170092003401580bd06da023c52a400dac1a004c024808e8013004c00580030d76385407a925303a23a62003c0130e1e188403d40038006001c0048a51002a104c00680ee801300d4009800701ea009471d801b011e0124004800f01fa13c4721913f052d00d6009800701ea006c0478049001a00043878dcf2686044411583331c3e3822006c003000e11cc00640258026002c001800701ea006c047841d1c8a08ec1198e2d1cee000200dc0130012009426b8003001e001c387801b09ce203c40c911b10361eb40c6832d082e000469889750cb629845318a5d253a14ec2db90288037004c00484d7000e03d4001800b0092006c01b8e3b00ca02d451f93ed14c100960098009000e03d4001800b004a2a3401a8049003602d471d803780fa449471c80c91c7d00d600780251522001c00480f5182a14ec721811500062a3452b822501dd00960098009000e03d4007808f009230540128e430a762b6c3e98b64804b004c001800701ea023c0248c15001e045489f82251bee06e401a4009801200dc1998024806f00240078c0d000630a401b8b110402189c2f28386806f00240038a8701ca2b42004c007001203a40c44009952e004c1758049001e001c04280f5001600dc12c8333026a177c212841d084638fc71d8e3900b6347c6a783a70fc600243ee803f1c1208d4612883d01b100fe009800701ea000c3878853245200041178e2c806f001c07a820707ce382201ac003000e2ae40778ad6804b004c001870f185203445ae4003802645640078007004a000c01b803f1486010c01a80b71f9e004c29d90b122b249548d5936501e500d600a8034807f004c01b9159004a000c003803f008239c492a8e1d019238e2020c00701ea382201fc0131136001c7e7887102cd00de0099159004a000c007800704023f2401b803f008202dc0268047009e00ac5cc8bf727de2a02027ca4d16324fbc57e404d80263f24aa58bad2466592454780e3108d0106009889b000e03d40b3403f810e2e7c56a946b23921eb4abf8bed0056305409d8c08806f001c6e14025802645640078007004a080401b80151486010c02080eb15da00fc55a4041982a51ac01fc0b71e5a4b0201bc013004a456401f8037011e2a2a01bc01322b2001c01b8faf16ee00ac1e78b5701ea018471c40378026456438782dd138e0db427587ab00c2205c27384d7008248cc01b8bfc8083004c04b83e7199e2fda01fc03f10721e9440889c705da49945b0403f8026456405b81fd065a226c2ef800f0e1e159c2b781b507460e7415e8357007e051c5128126807f004c363853721a2185c9ee948101c62c3c2d1804c806f038c0f140258026009444d9159000e03d4704820724aa040c2e18216804b001c00a8035001e001c52180070086004c8ac80b7000e14ec2b388390f4a520c20940038006004c0058589000e573a00dc007002a03d400d400d839e0892001c013001600dc00380f5002a000c0819125093e1a6412a4003879e00dc00a800701ea31b4015802500064ad400640038026001c07a80150056017422f800b0aee390c6368e3b092e51046fb81910b02158c967811302520a4c14b8bb7000500de009800f0e1e4e441f795e706663a3c1cc40259e96040a007c013001e081c069918b006e17dc01f80250d96321c1008afc807f185c9778284806f004c0078207000e456407a956d1b860234000400f8026003c0698697000e1c3c0278059097a58a42c1803700f20a5c540403780261a5c1998ced06ba0d6c19d80d3007e1c3cb148041002e001c086806923ae21cc8cd922d006e25e40fe8a6901b645e414b406980261a5c1998ced06ba001c07a86411b86593c723404f8026462c00b800b084a33d4667846d1336013a02cc041000e015c07580f51c7d013e0098697066633b4069801705761342020c0d3000e2b14009804100ae003c00b80070d964fbc446804f004a186430d8acf156a043403a815f15e1013e009800722b228bc0b58a508083001c57040258026003c8c585df016e009201fc00701ea1b2c5188c62804b004c34b815c801f004c003800f002e034c0278bac801f004c00b80d3175a305407595d90f56205c27384d70026005c6124007800e01e4009800703a2002c27e8013004a1c3c00381eb036a00fc0208059001e2d6c531810b16c9016601f8c2c801f00fc5568013008200fc012800725221c3c0f5800f066a047c080944917e1010601f800703a20cd460a8c2716f6047c553403f804a001c0e886c7007e3054020861900d2016400381d1004a00fc0208069182a0cd408f8aa280d3186460a8b690436297202cd53d15290106009800703a2305438781eb066a2d5453f811f17e900fe009915900b20094387800703a207ac0078335008214cc01f40598d161a3461440418026016401280072522456438781d103d6003c19a8069007e42c4761868b008101a60099159004a1c3c00381d103d606d40a2853b0386189c5a98099013a00140f286732c75) (ReplayFast.packedGroup 6 0x547c049941d2402077c01340a1813a01d425595a2813b027401c9490813b00e4061809d014602d4905941d0cea0282013c0b5014600e400080c300ea02149058027283a19ec33a803d0da61b5403880bd0abe06fc83580d902810276042908d1166025201cc09d13e203040668069007a00e4ac140cd844627449d340c1814602d4937409d93e20a1c034803d0da61b5c0f8810680eb032c042809d00ea023402080a3018242340668be70129033604e80cb00ea39dc04680b501aa22ca065c00700e201ec01e80690bed027604e80c380d2028601e8071000d0276042809d00560b2c830409d813a41840508223057202149d380cc8143089404ec085000208645c040798002030c2db941480eb013403c4007800e01e40268075013a4ee400280ed022e52449768fd0813b001c03c804d016a027400280cb269e03aa03ac08d000e01e42e29490800f021400390b7022a03cc02e956f010a0454b358edd225a038c0504007800e30a40428c3b0a76310a003c0752172001c678808d2921001e85d80fd1166189c04280070c42021411380ff007a19c430740ff8dae089c0038493278e041a07ec3cd01aa02d424f956e81ab0fec8d595a080eb03f403a90bb0b5e16c485188c5000101d62ef80750da6035404289d1026e1c6207ec5df00ea1b4c06a8085015e02d411290610002191c2d990bb026e428a079c115222d03ae064909a814f069c93440038006029a054c003015103a60018b00802f000c4744013802e004a019c00300650396129801281c3000c13440db82c2004a06cc00303cd034e0018afe81a3000c8b440cd800608a2062c00314890306001956a817f4fc400940bd8006468a05dc0032b7902de00195a6816b000caea40b180065842051c00324f9027e0018d46813b000c94c409b80062f3a04ccfc30025025e0018b8a812b000c5c64093800609e2048c00323f5023600192e4811727d40094085a29e004a041c003121101fe001923c80fb462c009407b8d8a004a03cc6c3002501de27c801280eb454400940738e0e004a038c70d002501be357801280d71aac00940698d32004a033c003179901960018b3e80c7000c5e0406180060d9202ec00305ad016e00181da80b3000c5384055800629ba029c00314e9013e0018a72809b17c4009404980062d1a023c00314a5010e0018b448083000c16c403f8d7e004a01ec6c1002500de0018b42806b000c5a5402b80062f5a012c003164d008e00182fc8037000c9be4015aada004a008c0030271003e00193ba801b000c5e1400b812e163a002c0130006003400580050be20f1c015800e800b42cc00180051f9e08dc116812f20bd0016009800b000a17c4859823b0466417c9278000800b004c002800b001a00448c5914f274639c4103817721424bac9348023074e009475f8e3f1eee00f482f956d018e02ec136800100c64f7c8224011800a4bac00a90b3040e3afc00d90af001639c420e817724d2428471f849709e2004200dc0130006002c00d80052162480c85784f9039203fa00ac0130006002c2ef8843000a4bac72f80010462417c972927d2baa42d4ab5855f0b62398c0a290b0800b00d4002800f8006003455683c71552417c31392e5216900160098003006e00d4005800d0d32559c2f886bf001e005436a803f0cf61bcc002403f801a003c8168037803600d60098003004a00ae82f83af05ad0096009800b231617c4a5e8235296607a47e740238026000c005918b0be2005c8b495bd20be52f411a93bd1f9d006e001800d04f24d5a005d0af09fa00340054015801a04ac08c400d8006006c7bb800d22d256f400a905e80370474a6592531c7d0056a5e823523d63f3a006c013215e13e4047400b8006004c00b870d001e003471f800b0d821a6400a83c720bd00560098003002e49f49728e77022655ac85a8e6314c6189c530400f800629149a6400d802603d429793e10e1a06c46f09099163613e4ab3858f26da014a005c013000613e4386800b20be0b6493e800f001a06c40e9400b8006053c52294bd003608ec11a80af21663f3c00a800a803752f411d8235216600541e781510b960fe200ac01300061c340a181b114d23504519400f8006038416c800d2482370a006c3cf0045002e9ba83cf01e50026009806f0d7601cc0678f70800f000c103814704520b647e04003800e2a2c0098009000e000c60a870f010e30245b0912709122e7c0f58ad48013001c5f68009000e3022004c0070006305425e8a8b010e2d843638489018a027c56a817f0c422c52001c0130006002404180f5009200341e7801500161aec0aa8e57011e2c6a004c013009200341e78015000e000c00586bb040e51ac0aa800916363f7a006c0130016000c35d802b00920054003820702aa51ac64980090036295a003c00d0d8e1b24365926d01d2003c0708a69066a026404e80070302061403c8077149e09ac531400f801a49b407486cb1462003c36380671485003e00686cd00a2370c060400d801e370c006400f8026003c00680e9000650fc00a800b0d662a8c540802514d201ac6a48e6f0c4a20e4299931903990096006801501d22a8c0078a81097a009400388cf0666019c55680550a6e479c5544025801a03a452f801b813e2932007c00d01d2006c00780130e1e01443d3807f14d1))) (q (ReplayFast.packedGroup 5 0x3ec0058c14803b007400fc01f001a018c02180158056014c027801501dd00ae16e869509ae0404a0389c9101e1ec407282fb043200aa00fc00f003e00a4018c1bd00620114039869d010d00c60188c29293a3072018c2dd001e1a4c10c80ef19fe39dc72f806d067a0204a0b402980522abc07792311cee397c03680931f8d00a600a80ef1551007e52f8029004e007a014c05716c9009ea038937103208d4078401f96de2d7452c804500e61a7200ec53b001a30a40088b5d01ba2962008c219068a00440004013840e01440628fba802348c473b8e5f1f8d003e00280f51b86016c0088df680172ddca4f8c248013001427e8006800b00140048a5f152e527c5454009800e01dc04740059b86002c002800700ee01c40f583ce800b004c005807f01b6001c03b8071001200140a8800f22da007c2bd80a5004e00a48bb83f9003a037c2e591ab2402020c9698d8d016100a6003807702a202bc256805d000e001403b80c92a01009e00380770026009c04d80c92109009e003807700e245dc1fc802f01be46ac2e580311daa480200fc3310a5e004c038897f0112060425581ab01650026005833101b6001c297814b00ee004c2bb8589016e007c00480f90136009c1fa93611096415a013c0130136001c2c4833101b614bc03b8c65030d007e9ae849f003a4f8400f818680130cec003807700260024047802720b6429401d804b001a150c0294027819e416484e84970095002e003814b00ee004c013800b0066004c030800700ee421406780b9210e42449ae806f0051002e00385890aee004c03080770ac631b4005943701263adc8478e37210e3dbc02f80c709e205c442f4027802601840038077004e49540548033811e024a013c005000e01dc0388105004e037c1fc83cd015e01744b14027800e01dc002810500260184037802904aa0fdc05785cb00ba000404b9302801f001c03b807127c2002c08283f722ee01a406f85cb015e01742de80a72401002e003807719d5001e065800700f6002c01384c9161e177c25880750d8e4f94061800b0962009c03a86c70c4e00cc868861b1641002e03a80070072002c0074039804e081c02083e701a63eea005c0710a6614fc005400f804e081c0208075001e3eec7d7942f0121009e01c8027007a02b405a810f00f339c4900403d807a009c9758039018602140888113005e035c05580a307f64bd431e8001260601e404a403da656009e01c802700365242013c007004e023401c800100e2022c01e86751d5e027472088712401027604280932605009e0618039010a027405083fb005e00740038071007a19d48d580f71c82) (q (ReplayFast.packedGroup 4 0x44405180788007000408880d7000e54ac001806b02de168c0008111005e006401681130156001c04c80030dae0384035932b015a035c110863d0346053404a933e800700040898111007e01a4055802d0442028c4b14001800a003c000806900060024026803f0dae1b54005800d12c657bc05d827b17b1003636b86d313e2041c155924f002d002e0208207246603a47dd4003800e001427e8005000201a4026803f00fa002c006801b017600440018a5f152e09bc556401180fa431c04f9090801b1b5c369896313e2041c00981bd00063df4068800c8017010c0058058801b258c831823523d63f52005c001000a023c001804d28720032000c00f000a00740058011001a018c00082dd2812013c00a80ef04321b9c036809326b5000602480470d224fbca038025101e2044036911b103620e400090290b6e4a7401a80bf08ba0192008c005001e0074005801f004e00445468c2901ce00c2013d1c514ad007e002800f003a002c0138c290022296409890f880230014007800b0022007a013c005001e00740058027285e007a013c005001e002c0138a5e803b0014007801d00173054014802b001630a40088b6880173054015803314ba03ec005403380225274552402b801a019c02a803727de03bc0368bac805300ac0148a5c8057) (ReplayFast.packedGroup 0 0x1180012a56044c08880ab005a035c001800500420882002c0010226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37107 : (runProg 6 (evenMask 217) (s37107,get4 s37107 0) p37107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h50 h56 h64 h68 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37107 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7586,(R u1 Z4 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4630,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1821,(R (R Z5741 u50 50) u114 114),Z1821,Z1821⟩,⟨(R u117 Z2749 117),(R Z7078 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z290,Z3880,(R Z7729 u44 44),Z290⟩,⟨Z1118,(R (R (R Z4853 u50 50) u76 76) u114 114),Z1118,Z1118⟩,⟨Z1974,Z6350,Z1974,Z1974⟩,⟨Z3018,(R Z7192 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z503,Z4095,(R Z7844 u44 44),Z503⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5240,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6895,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R Z3260 u125 125),Z7301,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z701,Z4402,Z701,Z701⟩,⟨Z1638,(R (R (R Z5498 u50 50) u91 91) u114 114),Z1638,Z1638⟩,⟨Z2491,(R Z6988 u44 44),Z2491,Z2491⟩,⟨Z3472,Z7455,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3724,Z7612,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z4690 u50 50) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,(R (R (R Z5790 u50 50) u107 107) u114 114),Z1856,Z1856⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7102,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3994 u76 76),(R Z7749 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z4882 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z6418,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7220,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4226,Z599,Z599⟩,⟨Z1490,(R (R Z5298 u50 50) u114 114),Z1490,Z1490⟩,⟨(R Z2344 u125 125),Z6916,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,Z7347,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4491 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,(R Z5550 u106 106),Z1657,Z1657⟩,⟨(R (R Z2530 u50 50) u53 53),Z7013,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3534,(R Z7485 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,Z7632,(R u1 Z41 1)⟩,⟨Z1044,(R Z4749 u76 76),Z1044,Z1044⟩,⟨(R u117 Z1905 117),(R (R Z5855 u50 50) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2881 56),(R (R Z7133 u28 28) u44 44),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4019 u76 76),(R Z7768 u28 28),(R u7 Z342 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z4969 u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2052,Z6526,Z2052,Z2052⟩,⟨Z3120,(R (R Z7253 u28 28) u44 44),Z3120,Z3120⟩⟩,⟨⟨Z646,(R (R Z4332 u91 91) u106 106),Z646,Z646⟩,⟨Z1556,(R Z5435 u91 91),Z1556,Z1556⟩,⟨Z2415,Z6933,Z2415,Z2415⟩,⟨Z3382,(R Z7388 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z779,Z4551,Z779,Z779⟩,⟨Z1712,(R (R (R Z5611 u50 50) u106 106) u114 114),Z1712,Z1712⟩,⟨Z2644,Z7036,Z2644,Z2644⟩,⟨Z3596,(R Z7518 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3858,(R (R Z7693 u28 28) u44 44),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1083,(R (R Z4808 u76 76) u91 91),Z1083,Z1083⟩,⟨Z1953,(R Z6130 u28 28),Z1953,Z1953⟩,⟨(R u57 Z2944 57),Z7156,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z440,(R Z4063 u91 91),(R Z7799 u44 44),Z440⟩,⟨(R u57 Z1248 57),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z7276,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z681,Z4371,Z681,Z681⟩,⟨Z1595,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),Z1595,Z1595⟩,⟨(R Z2453 u107 107),Z6968,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3437,Z7427,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z823 1),(R Z4591 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z5679 u107 107),Z1773,Z1773⟩,⟨(R u56 Z2671 56),Z7056,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3642,Z7547,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4647,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1830,(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),Z1830,Z1830⟩,⟨(R u117 Z2761 117),(R Z7085 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z7735 u28 28),(R Z294 u72 72)⟩,⟨Z1124,(R (R Z4860 u76 76) u106 106),Z1124,Z1124⟩,⟨(R u7 Z1981 7),Z6374,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7196,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u3 3),Z4114,(R Z7849 u44 44),(R Z518 u3 3)⟩,⟨Z1447,Z5246,Z1447,Z1447⟩,⟨(R Z2316 u46 46),Z6899,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3293 126),(R Z7322 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z705,(R Z4434 u107 107),Z705,Z705⟩,⟨Z1642,Z5514,Z1642,Z1642⟩,⟨Z2498,(R Z6993 u28 28),Z2498,Z2498⟩,⟨Z3503,Z7466,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,Z7616,(R u65 Z29 65)⟩,⟨(R u20 Z971 20),Z4706,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1867 u68 68),(R (R (R Z5802 u50 50) u107 107) u114 114),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2832 56),Z7107,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3999 u76 76),(R Z7753 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4889 u50 50) u76 76) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z6434 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3102,Z7224,Z3102,Z3102⟩⟩,⟨⟨Z623,(R (R Z4232 u50 50) u114 114),Z623,Z623⟩,⟨(R Z1498 u125 125),(R Z5419 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2382 126),Z6921,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3341,(R Z7356 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R Z4514 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5561,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7020,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,Z7494,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7650 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R (R Z4775 u76 76) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨(R u56 Z2888 56),Z7139,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4024 u76 76),Z7773,(R u1 Z392 1)⟩,⟨(R u56 Z1197 56),Z4983,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2067,(R Z6550 u28 28),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7258,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z651,(R Z4338 u91 91),Z651,Z651⟩,⟨Z1565,(R Z5441 u91 91),Z1565,Z1565⟩,⟨Z2429,Z6937,Z2429,Z2429⟩,⟨Z3388,Z7396,Z3388,Z3388⟩⟩,⟨⟨Z784,(R Z4558 u106 106),Z784,Z784⟩,⟨(R Z1735 u50 50),Z5630,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2648,Z7040,Z2648,Z2648⟩,⟨Z3611,(R Z7523 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R Z7701 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z4820 u50 50) u76 76) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1959,Z6146,Z1959,Z1959⟩,⟨(R u121 Z2949 121),Z7162,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4074,(R Z7812 u44 44),(R u26 Z456 26)⟩,⟨(R u26 Z1296 26),Z5034,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6710,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z7282,Z3231,Z3231⟩⟩,⟨⟨Z685,(R Z4382 u106 106),Z685,Z685⟩,⟨Z1603,(R (R Z5474 u91 91) u107 107),Z1603,Z1603⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6973,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3446,(R Z7440 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R Z4596 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u3 3),(R (R Z5696 u50 50) u114 114),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u56 Z2683 56),Z7060,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3651,(R Z7557 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R Z7595 u28 28),(R u1 Z17 1)⟩,⟨Z917,Z4667,Z917,Z917⟩,⟨(R Z1839 u44 44),(R (R (R Z5762 u50 50) u106 106) u114 114),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7091 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3974 u76 76),(R Z7739 u28 28),(R u7 Z302 7)⟩,⟨Z1128,(R (R Z4867 u76 76) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z6394,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7205 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4203,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1471 u30 30),(R (R Z5268 u106 106) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2323,(R Z6907 u28 28),Z2323,Z2323⟩,⟨(R u126 Z3306 126),(R Z7333 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4446 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R (R Z5526 u50 50) u114 114),Z1649,Z1649⟩,⟨Z2502,(R Z6998 u28 28),Z2502,Z2502⟩,⟨Z3519,(R Z7475 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,Z7621,(R u65 Z33 65)⟩,⟨(R u20 Z977 20),(R Z4737 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,(R (R Z5817 u50 50) u114 114),Z1871,Z1871⟩,⟨(R u117 Z2863 117),Z7121,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4008 u76 76),(R Z7760 u28 28),(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1167 71),(R Z4927 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨Z3106,(R Z7238 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z629,(R Z4315 u91 91),Z629,Z629⟩,⟨(R u126 Z1536 126),(R Z5423 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2394 126),Z6925,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,Z7365,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R Z4519 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5572 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z7025,Z2620,Z2620⟩,⟨Z3574,Z7498,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7673,(R u65 Z70 65)⟩,⟨(R u117 Z1062 117),(R (R Z4799 u76 76) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z6079,Z1931,Z1931⟩,⟨(R (R u56 Z2900 56) u64 64),Z7147,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4030 u76 76),(R Z7783 u44 44),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5012 u106 106) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z6562 u28 28),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 Z3200 126),Z7267,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,(R Z4343 u91 91),Z657,Z657⟩,⟨Z1578,(R (R Z5454 u91 91) u106 106),Z1578,Z1578⟩,⟨Z2437,Z6945,Z2437,Z2437⟩,⟨Z3415,Z7405,Z3415,Z3415⟩⟩,⟨⟨Z800,(R (R (R Z4566 u50 50) u106 106) u114 114),Z800,Z800⟩,⟨(R Z1760 u106 106),(R (R Z5638 u50 50) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,Z7044,Z2658,Z2658⟩,⟨Z3616,(R (R Z7527 u28 28) u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R (R (R Z4832 u50 50) u76 76) u114 114),Z1106,Z1106⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7173,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4082 u106 106),(R Z7823 u44 44),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5042 u50 50) u114 114),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,⟨Z3245,Z7290,Z3245,Z3245⟩⟩,⟨⟨Z690,(R Z4387 u107 107),Z690,Z690⟩,⟨Z1614,(R Z5481 u91 91),Z1614,Z1614⟩,⟨Z2481,Z6979,Z2481,Z2481⟩,⟨Z3452,(R Z7445 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z849 65),(R Z4602 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5716 u106 106),Z1797,Z1797⟩,⟨Z2700,Z7069,Z2700,Z2700⟩,⟨Z3663,Z7564,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7605,(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R (R Z4674 u50 50) u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1849,(R (R (R Z5777 u50 50) u106 106) u114 114),Z1849,Z1849⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7097 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3983 u76 76),(R Z7743 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R Z4871 u76 76) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7213,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4219 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,(R (R (R Z5279 u50 50) u107 107) u114 114),Z1479,Z1479⟩,⟨Z2334,Z6911,Z2334,Z2334⟩,⟨Z3321,Z7338,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4467,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1653,(R (R Z5536 u50 50) u114 114),Z1653,Z1653⟩,⟨Z2506,Z7003,Z2506,Z2506⟩,⟨Z3527,Z7481,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R Z7627 u44 44),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z4743 u76 76),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1899,(R (R Z5827 u50 50) u114 114),Z1899,Z1899⟩,⟨Z2868,(R Z7129 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4014 u76 76) u107 107),(R (R Z7764 u28 28) u44 44),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R Z4956 u91 91) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6502,Z2041,Z2041⟩,⟨Z3116,(R Z7249 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z637,(R Z4326 u91 91),Z637,Z637⟩,⟨(R Z1547 u90 90),(R Z5429 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2406,Z6929,Z2406,Z2406⟩,⟨Z3375,(R Z7384 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z771,Z4527,Z771,Z771⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z7030,Z2635,Z2635⟩,⟨Z3591,(R Z7508 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R Z7689 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R (R Z4804 u76 76) u91 91) u107 107),Z1076,Z1076⟩,⟨Z1943,Z6103,Z1943,Z1943⟩,⟨(R u57 Z2938 57),Z7152,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4054,(R Z7791 u44 44),(R u65 Z428 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5019 u106 106),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z6626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z7272,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4350 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1583,(R Z5459 u91 91),Z1583,Z1583⟩,⟨(R Z2449 u107 107),Z6959,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3427,Z7416,Z3427,Z3427⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4583 u106 106),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5652,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2663,(R Z7049 u44 44),Z2663,Z2663⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z267,Z3876,Z7721,Z267⟩,⟨Z1113,(R Z4842 u76 76),Z1113,Z1113⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z7182,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4087 u107 107),(R Z7828 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1364 u28 28),(R Z5214 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z6891 u28 28),Z2285,Z2285⟩,⟨Z3256,(R Z7297 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z695,Z4394,Z695,Z695⟩,⟨Z1633,(R Z5489 u91 91),Z1633,Z1633⟩,⟨Z2486,Z6984,Z2486,Z2486⟩,⟨Z3458,(R (R Z7449 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z856 65),Z4623,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z5720 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7073,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3671,(R Z7578 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R Z7588 u28 28),(R u1 Z5 1)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4642,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u4 Z1822 4),(R (R Z5742 u50 50) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2755 117),Z7080,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z291,Z3881,Z7732,Z291⟩,⟨Z1119,(R Z4854 u76 76),Z1119,Z1119⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,⟨(R u57 Z3019 57),Z7193,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z512,(R (R Z4098 u50 50) u114 114),(R Z7845 u44 44),Z512⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5241 u50 50) u114 114),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6896,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3261 u125 125),Z7314,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z702,Z4419,Z702,Z702⟩,⟨Z1639,(R Z5502 u91 91),Z1639,Z1639⟩,⟨Z2493,Z6989,Z2493,Z2493⟩,⟨Z3475,Z7456,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7613,(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4691 u50 50) u114 114),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1858,(R Z5794 u107 107),Z1858,Z1858⟩,⟨(R u126 Z2818 126),(R Z7103 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3995 u76 76),(R (R Z7750 u28 28) u44 44),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4883 u50 50) u76 76) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z6422,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7221,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4227,Z609,Z609⟩,⟨(R Z1495 u125 125),(R (R Z5301 u50 50) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2345 u125 125),Z6918,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,Z7348,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4492 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,(R (R (R Z5553 u50 50) u107 107) u114 114),Z1658,Z1658⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7016,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,Z7488,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R Z7646 u28 28),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z4750 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),(R (R Z5856 u50 50) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2882 56),(R Z7134 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4020 u76 76),Z7769,(R u7 Z343 7)⟩,⟨(R u56 Z1191 56),(R Z4970 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2057,Z6530,Z2057,Z2057⟩,⟨Z3121,(R Z7254 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z647,(R (R Z4334 u91 91) u107 107),Z647,Z647⟩,⟨Z1557,(R Z5436 u91 91),Z1557,Z1557⟩,⟨Z2418,Z6934,Z2418,Z2418⟩,⟨Z3384,Z7389,Z3384,Z3384⟩⟩,⟨⟨Z780,(R (R Z4554 u106 106) u107 107),Z780,Z780⟩,⟨Z1713,(R (R (R Z5619 u50 50) u107 107) u114 114),Z1713,Z1713⟩,⟨Z2645,Z7037,Z2645,Z2645⟩,⟨Z3608,Z7520,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3859,(R Z7695 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1088,(R (R Z4812 u76 76) u91 91),Z1088,Z1088⟩,⟨Z1954,(R Z6131 u28 28),Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z7158,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4067,Z7801,(R u26 Z450 26)⟩,⟨(R u121 Z1279 121),(R Z5028 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6694 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3209 126),Z7278,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z682,Z4378,Z682,Z682⟩,⟨(R Z1600 u91 91),(R (R Z5468 u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,Z6969,Z2454,Z2454⟩,⟨Z3441,Z7428,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z825 1),(R Z4592 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,(R (R Z5681 u50 50) u114 114),Z1779,Z1779⟩,⟨(R u56 Z2672 56),Z7057,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3644,(R Z7548 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z7592 u28 28),(R u1 Z13 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4648,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1831 4),(R (R Z5756 u106 106) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2764 117),Z7086,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z295 u72 72),Z3886,(R Z7736 u28 28),(R Z295 u72 72)⟩,⟨Z1125,(R (R (R (R Z4862 u50 50) u76 76) u106 106) u114 114),Z1125,Z1125⟩,⟨(R u7 Z1984 7),Z6378,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7198 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z519 u3 3),Z4119,(R Z7851 u44 44),(R Z519 u3 3)⟩,⟨Z1461,(R (R Z5252 u50 50) u114 114),Z1461,Z1461⟩,⟨(R Z2318 u46 46),Z6900,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3294 126),Z7326,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4435 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,(R (R Z5515 u50 50) u114 114),Z1643,Z1643⟩,⟨Z2499,(R Z6994 u28 28),Z2499,Z2499⟩,⟨Z3505,(R Z7470 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z7618,(R u65 Z30 65)⟩,⟨(R u20 (R u4 Z973 4) 20),Z4730,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R Z1868 u68 68),(R (R (R Z5805 u50 50) u107 107) u114 114),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2842,Z7112,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z330 71),(R Z4002 u76 76),(R Z7754 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4892 u50 50) u76 76) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z6438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3103,Z7225,Z3103,Z3103⟩⟩,⟨⟨Z625,Z4247,Z625,Z625⟩,⟨(R Z1499 u125 125),(R Z5420 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2384 126),(R Z6922 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3351,(R Z7357 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z4515 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),Z5564,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2613,Z7021,Z2613,Z2613⟩,⟨Z3569,Z7495,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7654,(R u65 Z67 65)⟩,⟨Z1054,(R Z4776 u76 76),Z1054,Z1054⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u56 Z2890 56),(R Z7141 u44 44),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4026 u50 50) u76 76) u114 114),Z7777,(R u1 Z398 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4985 u50 50) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2078 u72 72),(R (R Z6554 u28 28) u44 44),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7259,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z652,(R Z4339 u91 91),Z652,Z652⟩,⟨Z1566,(R Z5442 u91 91),Z1566,Z1566⟩,⟨Z2430,Z6938,Z2430,Z2430⟩,⟨Z3390,Z7398,Z3390,Z3390⟩⟩,⟨⟨Z787,(R Z4559 u106 106),Z787,Z787⟩,⟨Z1739,(R (R Z5632 u50 50) u114 114),Z1739,Z1739⟩,⟨Z2649,Z7041,Z2649,Z2649⟩,⟨Z3613,(R Z7524 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,Z7705,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),(R Z4825 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1960,Z6182,Z1960,Z1960⟩,⟨(R u121 Z2951 121),(R Z7163 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4076,(R Z7813 u44 44),(R u26 Z459 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5035,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6884,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3232 u64 64),(R Z7283 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z686,(R Z4383 u106 106),Z686,Z686⟩,⟨(R Z1604 u91 91),(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6975,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3447,Z7442,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u3 3),(R (R Z5697 u50 50) u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7061,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3653,Z7559,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3710,(R Z7596 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u20 Z919 20),Z4670,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1845,(R Z5766 u106 106),Z1845,Z1845⟩,⟨(R (R u117 Z2770 117) u125 125),Z7092,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3975 u76 76),(R Z7740 u28 28),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z4868 u76 76) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6395,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7207,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4211,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5269 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2325,Z6908,Z2325,Z2325⟩,⟨(R Z3315 u120 120),Z7334,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4447 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,Z5531,Z1650,Z1650⟩,⟨Z2503,(R Z6999 u28 28),Z2503,Z2503⟩,⟨Z3521,Z7476,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R Z7623 u44 44),(R u65 Z34 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z4738 u76 76),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1893,Z5821,Z1893,Z1893⟩,⟨(R u117 Z2864 117),(R Z7124 u44 44),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4010 u76 76) u106 106),(R Z7761 u28 28),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1169 71),Z4929,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2031,Z6471,Z2031,Z2031⟩,⟨Z3107,(R Z7244 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z631,(R Z4316 u91 91),Z631,Z631⟩,⟨(R u126 Z1541 126),(R Z5424 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,⟨Z3359,Z7377,Z3359,Z3359⟩⟩,⟨⟨Z754,(R Z4520 u107 107),Z754,Z754⟩,⟨(R u65 Z1694 65),(R (R Z5575 u50 50) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7026,Z2623,Z2623⟩,⟨Z3575,Z7499,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R Z7674 u44 44),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),(R (R Z4800 u76 76) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1936,Z6098,Z1936,Z1936⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7148 u44 44),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4042 u76 76),Z7784,(R u65 Z422 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5013 u106 106),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6566 u28 28),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 Z3201 126),(R Z7268 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,(R (R (R Z4346 u50 50) u91 91) u114 114),Z663,Z663⟩,⟨Z1579,(R (R Z5455 u91 91) u107 107),Z1579,Z1579⟩,⟨Z2441,Z6952,Z2441,Z2441⟩,⟨Z3422,(R Z7407 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R (R (R Z4567 u50 50) u106 106) u114 114),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R Z1761 u114 114),(R (R Z5641 u50 50) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2660,Z7045,Z2660,Z2660⟩,⟨Z3617,(R Z7528 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R Z7714 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z4833 u76 76),Z1107,Z1107⟩,⟨Z1965,Z6206,Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7175,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4083 u106 106),Z7825,(R (R Z488 u76 76) u106 106)⟩,⟨Z1355,(R (R Z5045 u50 50) u114 114),Z1355,Z1355⟩,⟨(R Z2210 u44 44),Z6888,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3246,Z7293,Z3246,Z3246⟩⟩,⟨⟨Z691,(R Z4388 u107 107),Z691,Z691⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5482 u50 50) u91 91) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6980,Z2482,Z2482⟩,⟨Z3454,(R Z7446 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R Z4614 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z5717 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7070,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3665,Z7566,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7606,(R u65 Z22 65)⟩,⟨(R Z943 u3 3),(R (R Z4675 u50 50) u114 114),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1850,(R (R (R Z5778 u50 50) u106 106) u114 114),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7098,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3984 u76 76),(R (R Z7744 u28 28) u44 44),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z4875 u76 76) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),Z7216,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4220 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,(R Z5280 u107 107),Z1481,Z1481⟩,⟨Z2336,Z6912,Z2336,Z2336⟩,⟨Z3325,(R Z7339 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z4472,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,Z5537,Z1654,Z1654⟩,⟨Z2507,Z7004,Z2507,Z2507⟩,⟨Z3528,Z7482,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,(R Z7628 u44 44),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z4744 u76 76),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R u117 Z1900 117),(R (R Z5838 u50 50) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2869,(R Z7130 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4015 u76 76) u107 107),(R (R Z7765 u28 28) u44 44),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1175 71),(R (R Z4957 u91 91) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2042 56),Z6506,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3117,(R Z7250 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z638,(R Z4327 u91 91),Z638,Z638⟩,⟨Z1553,(R Z5430 u91 91),Z1553,Z1553⟩,⟨Z2407,Z6930,Z2407,Z2407⟩,⟨Z3376,Z7385,Z3376,Z3376⟩⟩,⟨⟨Z774,Z4528,Z774,Z774⟩,⟨(R u65 Z1701 65),(R (R Z5592 u50 50) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R Z7033 u44 44),Z2640,Z2640⟩,⟨Z3593,(R Z7512 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3835,(R Z7690 u28 28),(R u20 (R u4 Z155 4) 20)⟩,⟨Z1077,(R (R Z4805 u76 76) u91 91),Z1077,Z1077⟩,⟨(R Z1945 u46 46),Z6110,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2940 57),Z7153,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4055,(R Z7792 u44 44),(R u65 Z430 65)⟩,⟨Z1235,(R Z5020 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z6634,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),Z7273,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4362 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1588,(R Z5463 u91 91),Z1588,Z1588⟩,⟨(R Z2450 u107 107),(R Z6961 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3428,Z7417,Z3428,Z3428⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4586 u106 106),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1765,(R (R Z5657 u50 50) u114 114),Z1765,Z1765⟩,⟨Z2664,Z7051,Z2664,Z2664⟩,⟨Z3632,(R Z7535 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z268,Z3877,(R Z7723 u44 44),Z268⟩,⟨Z1114,(R (R (R Z4843 u50 50) u76 76) u114 114),Z1114,Z1114⟩,⟨Z1971,Z6271,Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z7183,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4090,Z7830,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1365 u28 28),(R (R (R Z5216 u50 50) u91 91) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6892,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3257,Z7298,Z3257,Z3257⟩⟩,⟨⟨Z696,(R (R Z4398 u50 50) u114 114),Z696,Z696⟩,⟨Z1634,(R Z5493 u91 91),Z1634,Z1634⟩,⟨Z2487,Z6985,Z2487,Z2487⟩,⟨Z3469,(R Z7450 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z859,Z4624,Z859,Z859⟩,⟨(R Z1817 u107 107),(R (R Z5726 u50 50) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7074,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3672,Z7581,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7589 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4643,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1825 4),(R (R Z5753 u106 106) u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2757 117),Z7082,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z292,Z3882,(R Z7733 u28 28),Z292⟩,⟨Z1121,(R Z4858 u76 76),Z1121,Z1121⟩,⟨Z1976,(R Z6362 u28 28),Z1976,Z1976⟩,⟨(R u57 Z3020 57),Z7194,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4099 u50 50) u114 114),Z7847,(R Z514 u3 3)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5242,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2295,(R Z6897 u44 44),Z2295,Z2295⟩,⟨(R Z3263 u125 125),(R Z7316 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z703,Z4427,Z703,Z703⟩,⟨Z1640,(R Z5508 u91 91),Z1640,Z1640⟩,⟨Z2495,Z6990,Z2495,Z2495⟩,⟨Z3500,Z7461,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7614 u44 44),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4692 u50 50) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1861,(R (R (R Z5796 u50 50) u107 107) u114 114),Z1861,Z1861⟩,⟨Z2825,Z7104,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z3996 u76 76),(R Z7751 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z4884 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z6426,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7222,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4230 u50 50) u114 114),Z620,Z620⟩,⟨(R Z1496 u125 125),(R (R Z5302 u50 50) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2346 u125 125),Z6919,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,Z7350,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),Z4506,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5558 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z7017,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R Z7647 u28 28),(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),(R Z4771 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),(R (R Z5862 u50 50) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2884 56),(R Z7135 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z387,(R Z4022 u76 76),Z7770,Z387⟩,⟨(R u20 Z1193 20),(R (R Z4973 u50 50) u114 114),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2058,(R Z6538 u28 28),Z2058,Z2058⟩,⟨Z3123,(R Z7255 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z649,(R (R Z4335 u91 91) u107 107),Z649,Z649⟩,⟨Z1560,(R (R (R Z5437 u50 50) u91 91) u114 114),Z1560,Z1560⟩,⟨Z2423,Z6935,Z2423,Z2423⟩,⟨Z3385,Z7390,Z3385,Z3385⟩⟩,⟨⟨Z782,(R (R Z4555 u106 106) u107 107),Z782,Z782⟩,⟨Z1723,Z5625,Z1723,Z1723⟩,⟨Z2646,Z7038,Z2646,Z2646⟩,⟨Z3609,Z7521,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,Z3860,(R Z7696 u28 28),Z194⟩,⟨(R Z1097 u30 30),(R Z4813 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1956,Z6138,Z1956,Z1956⟩,⟨(R u57 Z2947 57),(R Z7159 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z452 26),Z4068,(R Z7808 u44 44),(R u26 Z452 26)⟩,⟨(R u121 Z1280 121),Z5029,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6695 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7279 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z683,Z4379,Z683,Z683⟩,⟨(R Z1601 u91 91),(R (R Z5472 u91 91) u106 106),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2463,Z6970,Z2463,Z2463⟩,⟨Z3443,Z7437,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R Z4594 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1787 u3 3),(R (R Z5687 u50 50) u114 114),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7058 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3645,Z7550,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R (R Z7593 u28 28) u44 44),(R u1 Z15 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4650 u50 50) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1834 4),(R (R Z5760 u106 106) u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7089,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z296 u72 72),Z3899,(R (R Z7737 u28 28) u44 44),(R Z296 u72 72)⟩,⟨Z1126,(R (R Z4863 u76 76) u106 106),Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z6382,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7199,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4195 u91 91),Z7852,(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1469 u30 30),Z5261,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2319 u46 46),Z6901,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3302 126),Z7329,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4439,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1644,Z5516,Z1644,Z1644⟩,⟨Z2500,(R Z6995 u28 28),Z2500,Z2500⟩,⟨Z3512,Z7472,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R Z7619 u44 44),(R u65 Z31 65)⟩,⟨(R u20 Z974 20),(R Z4734 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1869 u68 68),(R (R (R Z5806 u50 50) u107 107) u114 114),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2851 u53 53),(R Z7118 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4006 u76 76),(R Z7756 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4893 u50 50) u76 76) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6442,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3104,Z7231,Z3104,Z3104⟩⟩,⟨⟨Z626,Z4251,Z626,Z626⟩,⟨(R u126 Z1530 126),(R (R Z5421 u91 91) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),Z6923,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,(R Z7359 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z4516 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R Z5566 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2616,Z7022,Z2616,Z2616⟩,⟨Z3570,Z7496,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7657,(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4778 u50 50) u76 76) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,Z6058,Z1925,Z1925⟩,⟨(R u56 Z2897 56),Z7145,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4027 u50 50) u76 76) u114 114),(R Z7778 u44 44),(R u65 Z415 65)⟩,⟨Z1210,(R (R Z4996 u50 50) u114 114),Z1210,Z1210⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z6555 u28 28) u44 44),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u62 Z3181 62),Z7262,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z653,(R Z4340 u91 91),Z653,Z653⟩,⟨Z1574,(R (R (R Z5448 u50 50) u91 91) u114 114),Z1574,Z1574⟩,⟨Z2431,Z6939,Z2431,Z2431⟩,⟨Z3412,(R Z7401 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z788,(R Z4560 u106 106),Z788,Z788⟩,⟨Z1751,Z5633,Z1751,Z1751⟩,⟨Z2651,Z7042,Z2651,Z2651⟩,⟨Z3614,(R Z7525 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R Z7708 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z4828 u76 76) u106 106),Z1103,Z1103⟩,⟨Z1961,Z6183,Z1961,Z1961⟩,⟨(R u121 Z2952 121),(R Z7167 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4078,Z7820,(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5036 u50 50) u114 114),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2200,Z6885,Z2200,Z2200⟩,⟨(R Z3233 u64 64),Z7285,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z687,(R Z4384 u106 106),Z687,Z687⟩,⟨(R Z1605 u91 91),(R (R Z5479 u91 91) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6976,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3449,Z7443,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4599 u50 50) u107 107) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R (R (R Z5711 u50 50) u106 106) u114 114),Z1792,Z1792⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7062,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3656,(R Z7561 u44 44),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7599,(R u65 Z19 65)⟩,⟨(R u20 Z921 20),Z4671,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1846,(R (R (R Z5768 u50 50) u106 106) u114 114),Z1846,Z1846⟩,⟨(R (R u117 Z2771 117) u125 125),Z7093,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3976 u76 76),(R Z7741 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z4869 u76 76) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7209,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4215 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1473,(R (R (R Z5271 u50 50) u106 106) u114 114),Z1473,Z1473⟩,⟨Z2330,Z6909,Z2330,Z2330⟩,⟨Z3317,Z7336,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),Z4462,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1651,(R Z5532 u106 106),Z1651,Z1651⟩,⟨Z2504,(R Z7000 u28 28),Z2504,Z2504⟩,⟨Z3522,Z7478,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7625,Z35⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z4741 u76 76) u106 106),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R Z1894 u53 53),(R (R Z5823 u50 50) u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2865 117),Z7126,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4011 u76 76) u106 106),(R Z7762 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z4931 u50 50) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,(R Z6494 u28 28),Z2035,Z2035⟩,⟨Z3114,Z7246,Z3114,Z3114⟩⟩,⟨⟨Z632,(R Z4319 u91 91),Z632,Z632⟩,⟨(R u126 Z1542 126),(R (R (R Z5425 u50 50) u91 91) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2402,Z6927,Z2402,Z2402⟩,⟨Z3372,Z7378,Z3372,Z3372⟩⟩,⟨⟨Z758,Z4523,Z758,Z758⟩,⟨(R u65 Z1695 65),(R (R Z5576 u50 50) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R Z7027 u44 44),Z2629,Z2629⟩,⟨Z3579,Z7500,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7676,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z4802 u76 76) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6099,Z1937,Z1937⟩,⟨(R (R u56 Z2903 56) u64 64),Z7149,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4043 u76 76),Z7786,(R u65 Z424 65)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R (R Z5015 u50 50) u106 106) u114 114),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨(R u126 Z3202 126),Z7269,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4347 u50 50) u91 91) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1581,(R Z5457 u91 91),Z1581,Z1581⟩,⟨Z2443,Z6953,Z2443,Z2443⟩,⟨Z3424,Z7409,Z3424,Z3424⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4570 u106 106),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5642 u50 50) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2661,Z7046,Z2661,Z2661⟩,⟨Z3618,(R Z7529 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,Z7716,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z4837 u76 76),Z1108,Z1108⟩,⟨Z1966,Z6210,Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z7180,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4084 u106 106),Z7826,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1358,(R (R Z5046 u50 50) u114 114),Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6889,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3254,Z7294,Z3254,Z3254⟩⟩,⟨⟨Z692,Z4390,Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5486 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2484,Z6981,Z2484,Z2484⟩,⟨Z3455,(R Z7447 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z853 65),(R Z4618 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5718 u107 107),Z1814,Z1814⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7071,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3668,(R Z7568 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7608 u44 44),(R u65 Z23 65)⟩,⟨Z956,(R (R Z4687 u50 50) u114 114),Z956,Z956⟩,⟨Z1852,(R Z5782 u106 106),Z1852,Z1852⟩,⟨(R u62 Z2792 62),Z7100,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z3990 u76 76) u91 91),(R Z7745 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1141 7),(R Z4876 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z6411 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7217 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u4 Z557 4),Z4223,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,(R (R Z5286 u50 50) u114 114),Z1485,Z1485⟩,⟨Z2339,Z6914,Z2339,Z2339⟩,⟨Z3326,Z7340,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R Z4474 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,(R (R Z5542 u106 106) u107 107),Z1655,Z1655⟩,⟨(R u57 Z2521 57),Z7006,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,(R Z7483 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,Z7630,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4745 u50 50) u76 76) u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1902,(R (R Z5841 u50 50) u114 114),Z1902,Z1902⟩,⟨(R Z2876 u120 120),(R Z7131 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4016 u76 76) u107 107),(R Z7766 u28 28),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1182,(R Z4958 u91 91),Z1182,Z1182⟩,⟨(R u56 Z2044 56),Z6514,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3118,(R Z7251 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z641,(R (R Z4330 u91 91) u106 106),Z641,Z641⟩,⟨Z1554,(R Z5431 u91 91),Z1554,Z1554⟩,⟨Z2412,Z6931,Z2412,Z2412⟩,⟨Z3378,Z7386,Z3378,Z3378⟩⟩,⟨⟨Z777,(R (R Z4531 u50 50) u114 114),Z777,Z777⟩,⟨(R u65 Z1703 65),Z5597,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z7034,Z2642,Z2642⟩,⟨Z3594,Z7514,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3837,(R Z7691 u28 28),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1079,(R (R Z4806 u76 76) u91 91),Z1079,Z1079⟩,⟨(R Z1948 u46 46),Z6111,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2941 57),(R Z7154 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4056,Z7797,(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5021 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2095 57),Z6646,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7274 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z679,(R Z4366 u91 91),Z679,Z679⟩,⟨Z1589,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1589,Z1589⟩,⟨Z2451,Z6964,Z2451,Z2451⟩,⟨Z3430,(R Z7419 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z811,(R Z4587 u106 106),Z811,Z811⟩,⟨Z1766,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1766,Z1766⟩,⟨Z2665,Z7054,Z2665,Z2665⟩,⟨Z3633,(R Z7542 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z269,Z3878,(R Z7727 u44 44),Z269⟩,⟨Z1115,(R Z4851 u76 76),Z1115,Z1115⟩,⟨Z1972,Z6298,Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u125 125),Z7185,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,Z4091,Z7831,Z493⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5229 u50 50) u114 114),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6893,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R Z3258 u125 125),Z7299,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z699,(R (R Z4399 u50 50) u114 114),Z699,Z699⟩,⟨Z1635,(R (R (R Z5494 u50 50) u91 91) u114 114),Z1635,Z1635⟩,⟨Z2488,Z6986,Z2488,Z2488⟩,⟨Z3470,(R Z7451 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z864,(R (R Z4627 u50 50) u114 114),Z864,Z864⟩,⟨Z1818,(R (R Z5732 u50 50) u114 114),Z1818,Z1818⟩,⟨(R u117 Z2746 117),Z7075,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3674,Z7582,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7590 u28 28),(R u1 Z7 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4646,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1828 4),(R (R Z5754 u106 106) u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2758 117),Z7084,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z293,Z3883,(R Z7734 u28 28),Z293⟩,⟨Z1123,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1123,Z1123⟩,⟨Z1977,(R Z6363 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7195,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4100 u50 50) u114 114),Z7848,(R Z515 u3 3)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5245,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,⟨(R u126 Z3291 126),Z7320,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z704,(R Z4431 u106 106),Z704,Z704⟩,⟨Z1641,Z5509,Z1641,Z1641⟩,⟨Z2497,Z6991,Z2497,Z2497⟩,⟨Z3501,(R Z7464 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,Z7615,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z4702,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1866 u68 68),(R Z5801 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2830 56),Z7105,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3998 u76 76),(R Z7752 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z4888 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z6430,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7223 u44 44),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4231 u50 50) u114 114),Z621,Z621⟩,⟨(R Z1497 u125 125),(R Z5418 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2377 126),Z6920,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3339,(R Z7355 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),Z4510,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5560 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7019,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R Z7491 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7649 u28 28),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z4774 u76 76) u106 106),Z1051,Z1051⟩,⟨(R u117 Z1914 117),(R Z5915 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2885 56),(R Z7136 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4023 u76 76),(R Z7772 u44 44),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4981 u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2061,(R Z6542 u28 28),Z2061,Z2061⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z650,(R (R Z4336 u91 91) u107 107),Z650,Z650⟩,⟨Z1564,(R Z5438 u91 91),Z1564,Z1564⟩,⟨Z2425,(R Z6936 u28 28),Z2425,Z2425⟩,⟨Z3386,Z7391,Z3386,Z3386⟩⟩,⟨⟨Z783,(R (R Z4556 u106 106) u107 107),Z783,Z783⟩,⟨Z1734,(R (R Z5626 u50 50) u114 114),Z1734,Z1734⟩,⟨Z2647,Z7039,Z2647,Z2647⟩,⟨Z3610,(R Z7522 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,Z7699,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z4816 u76 76) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u58 58),Z7160,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z453,Z4071,Z7810,Z453⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5030 u50 50) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6698 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨Z684,Z4380,Z684,Z684⟩,⟨(R Z1602 u91 91),(R (R Z5473 u91 91) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6971,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3445,Z7439,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z828 1),(R Z4595 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1788 u3 3),(R (R Z5693 u50 50) u114 114),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u20 Z2675 20),Z7059,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3647,Z7552,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R Z7594 u28 28),(R u1 Z16 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4651 u50 50) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1837 4),(R Z5761 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7090,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z297 u72 72),Z3919,(R Z7738 u28 28),(R Z297 u72 72)⟩,⟨Z1127,(R (R Z4866 u76 76) u106 106),Z1127,Z1127⟩,⟨(R u7 Z1987 7),(R Z6386 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z7200,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4199,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1470 u30 30),(R (R Z5262 u50 50) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2320 u46 46),Z6905,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3303 126),Z7332,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4443,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,Z5519,Z1646,Z1646⟩,⟨Z2501,(R Z6996 u28 28),Z2501,Z2501⟩,⟨Z3517,Z7474,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7620,(R u65 Z32 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z4736 u76 76) u91 91),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R Z1870 u68 68),(R Z5810 u107 107),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u117 Z2862 117),Z7119,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4007 u76 76),(R (R Z7759 u28 28) u44 44),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z4897 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6446,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3105,Z7232,Z3105,Z3105⟩⟩,⟨⟨Z628,(R Z4314 u91 91),Z628,Z628⟩,⟨(R u126 Z1535 126),(R (R Z5422 u91 91) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),Z6924,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z7364,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z4518 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5571,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7024,Z2619,Z2619⟩,⟨Z3572,(R Z7497 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,Z7668,(R u65 Z69 65)⟩,⟨(R u117 Z1058 117),(R Z4783 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,(R Z6062 u28 28),Z1928,Z1928⟩,⟨(R (R u56 Z2899 56) u64 64),Z7146,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4028 u50 50) u76 76) u114 114),Z7782,(R u65 Z418 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5006 u50 50) u114 114),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z6559 u28 28),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7265,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z654,(R Z4342 u91 91),Z654,Z654⟩,⟨Z1577,(R Z5453 u91 91),Z1577,Z1577⟩,⟨Z2435,Z6940,Z2435,Z2435⟩,⟨Z3413,Z7404,Z3413,Z3413⟩⟩,⟨⟨Z794,(R Z4562 u106 106),Z794,Z794⟩,⟨(R (R Z1759 u106 106) u114 114),Z5637,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2656,(R Z7043 u28 28),Z2656,Z2656⟩,⟨Z3615,(R Z7526 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,Z7709,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z4831 u76 76),Z1105,Z1105⟩,⟨Z1962,(R Z6194 u28 28),Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z7170,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z462,Z4079,Z7822,Z462⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5041,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2204,Z6886,Z2204,Z2204⟩,⟨(R Z3234 u64 64),(R Z7287 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z689,(R Z4386 u107 107),Z689,Z689⟩,⟨Z1606,(R (R Z5480 u91 91) u107 107),Z1606,Z1606⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6977,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3451,(R Z7444 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R Z5712 u106 106),Z1794,Z1794⟩,⟨(R u20 Z2686 20),Z7068,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3661,(R Z7563 u44 44),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7601 u44 44),(R u65 Z20 65)⟩,⟨(R u20 Z922 20),Z4672,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1847,(R (R (R Z5774 u50 50) u106 106) u114 114),Z1847,Z1847⟩,⟨Z2772,Z7096,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z308 7),(R Z3982 u76 76),(R Z7742 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z4870 u50 50) u76 76) u107 107) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6402,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R Z7211 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z547,(R Z4216 u106 106),Z547,Z547⟩,⟨Z1476,(R Z5277 u107 107),Z1476,Z1476⟩,⟨Z2332,Z6910,Z2332,Z2332⟩,⟨Z3319,Z7337,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z4466,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,(R Z5533 u107 107),Z1652,Z1652⟩,⟨Z2505,Z7002,Z2505,Z2505⟩,⟨Z3524,(R Z7479 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,Z7626,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 Z983 20),(R (R Z4742 u76 76) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1897 u53 53),(R (R Z5826 u50 50) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2866 117),(R Z7128 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4012 u76 76) u106 106),(R (R Z7763 u28 28) u44 44),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z4952 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2038 56),(R Z6495 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3115,(R Z7248 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z635,(R Z4322 u91 91),Z635,Z635⟩,⟨(R u126 Z1546 126),(R Z5426 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,(R Z6928 u44 44),Z2404,Z2404⟩,⟨Z3373,Z7383,Z3373,Z3373⟩⟩,⟨⟨Z770,Z4524,Z770,Z770⟩,⟨(R u65 Z1698 65),Z5580,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7028,Z2632,Z2632⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R Z7688 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R (R Z4803 u76 76) u91 91) u106 106),Z1070,Z1070⟩,⟨Z1940,Z6102,Z1940,Z1940⟩,⟨(R (R u56 Z2904 56) u64 64),Z7150,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4046 u76 76),(R Z7787 u44 44),(R u65 Z427 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5016 u106 106),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R Z6614 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),Z7270,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4348 u50 50) u91 91) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R (R (R Z5458 u50 50) u91 91) u114 114),Z1582,Z1582⟩,⟨(R Z2448 u107 107),(R Z6955 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z808 u72 72),(R Z4582 u106 106),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5646,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2662,Z7047,Z2662,Z2662⟩,⟨Z3619,(R Z7530 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z3875,(R Z7719 u44 44),Z247⟩,⟨Z1112,(R Z4838 u76 76),Z1112,Z1112⟩,⟨Z1968,Z6247,Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z7181,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4086 u107 107),(R Z7827 u44 44),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1363 u28 28),(R Z5208 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2213 u44 44),Z6890,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3255,Z7295,Z3255,Z3255⟩⟩,⟨⟨Z693,Z4391,Z693,Z693⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5488 u50 50) u91 91) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z6982 u28 28),Z2485,Z2485⟩,⟨Z3456,(R Z7448 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R Z4619 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5719 u50 50) u107 107) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7072 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3670,Z7572,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7609,(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4688 u50 50) u114 114),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1855,(R Z5789 u107 107),Z1855,Z1855⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7101,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3992 u76 76) u91 91),(R Z7747 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4877 u50 50) u76 76) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6414,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z7219,Z3071,Z3071⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4224,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1487,(R (R Z5292 u50 50) u114 114),Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z6915,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z7342,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R Z4478 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R (R (R Z5545 u50 50) u106 106) u114 114),Z1656,Z1656⟩,⟨(R u57 Z2522 57),Z7009,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3533,(R Z7484 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7631,(R u1 Z40 1)⟩,⟨Z1023,(R Z4746 u76 76),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z5842 u50 50) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2879 56),(R Z7132 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4018 u76 76),(R Z7767 u28 28),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2047 56),(R Z6518 u44 44),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3119,(R Z7252 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z644,(R (R Z4331 u91 91) u106 106),Z644,Z644⟩,⟨Z1555,(R Z5432 u91 91),Z1555,Z1555⟩,⟨Z2413,Z6932,Z2413,Z2413⟩,⟨Z3380,Z7387,Z3380,Z3380⟩⟩,⟨⟨Z778,Z4546,Z778,Z778⟩,⟨(R u65 Z1704 65),(R (R Z5602 u50 50) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z7035,Z2643,Z2643⟩,⟨Z3595,Z7515,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3854,(R Z7692 u28 28),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1082,(R (R (R (R Z4807 u50 50) u76 76) u91 91) u114 114),Z1082,Z1082⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u57 Z2943 57),Z7155,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z436,(R Z4062 u91 91),Z7798,Z436⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5022 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2126 121),Z6650,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),Z7275,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z680,(R Z4367 u91 91),Z680,Z680⟩,⟨Z1594,(R (R Z5465 u91 91) u106 106),Z1594,Z1594⟩,⟨(R Z2452 u107 107),Z6965,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3433,Z7421,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z817 1),(R Z4590 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R (R (R Z5674 u50 50) u107 107) u114 114),Z1770,Z1770⟩,⟨Z2666,Z7055,Z2666,Z2666⟩,⟨Z3635,Z7544,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z270,Z3879,(R Z7728 u44 44),Z270⟩,⟨Z1116,(R Z4852 u76 76),Z1116,Z1116⟩,⟨Z1973,(R Z6310 u28 28),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7189,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,Z4094,(R Z7843 u44 44),Z499⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5238 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6894,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R Z3259 u125 125),Z7300,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z700,(R (R Z4400 u50 50) u114 114),Z700,Z700⟩,⟨Z1637,(R (R (R Z5497 u50 50) u91 91) u114 114),Z1637,Z1637⟩,⟨Z2489,Z6987,Z2489,Z2489⟩,⟨Z3471,Z7454,Z3471,Z3471⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z4628 u50 50) u114 114),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1819,(R (R Z5738 u50 50) u114 114),Z1819,Z1819⟩,⟨(R u117 Z2748 117),Z7076,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3675,(R Z7584 u44 44),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37107 ok37107)
