import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32581 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630871130) (lf 8560081973902582349860) (lf 155653)) (node (lf 1026915284114751620) (lf 15301853284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769480) (lf 1053962166686400596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61030076801067) (lf 134703462727750) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 221195) (lf 864793387331960843) (lf 1071967769371164714) (lf 221195)) (node (lf 864788446912544912) (lf 109956800512052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040730831) (lf 1103500665089097736) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 936849886690279432) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 123154363039840) (lf 127555697705054) (lf 14027202705)) (node (lf 106115691405471) (lf 1035940071326974006) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 1130534358420930582) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 7453340366678639755276) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 12885426230) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1008911876090396736) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 134703730999338) (lf 15772442787) (lf 15772442787)) (node (lf 3227973) (lf 891813891356016662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 94567328546860) (lf 101166210170918) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1008900880973873196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 8634085152666482901082) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 138002668699728) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 1026926274868150283) (lf 7453367408067613327408) (lf 112711552868493)) (node (lf 3557179428) (lf 128649974677556) (lf 3557179428) (lf 3557179428)) (node (lf 1008921229322191048) (lf 1130500272888872972) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040503) (lf 8781532959386884407304) (lf 1040503) (lf 1040503))) (node (node (lf 46732801122323) (lf 10469425180) (lf 7674737355146901635140) (lf 46732801122323)) (node (lf 141300197744817) (lf 1053965465221333046) (lf 141300197744817) (lf 141300197744817)) (node (lf 1126020317460381850) (lf 1103473179177041956) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260681) (lf 7969669061156398088212) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 128655343566906) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 1035933475868033088) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9003056068993060733092) (lf 1103496269726875696) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309929) (lf 7674737329858134196246) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630683653) (lf 1053936880133685292) (lf 7969876236634862157862) (lf 4630683653)) (node (lf 103915460010125) (lf 981879285223211052) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 1117015861346893920) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 7969624018563054534664) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 1053954472319729740) (lf 8560262124484747264048) (lf 81605370723245044590002182)) (node (lf 34638576115755) (lf 128651317035060) (lf 34638576115755) (lf 34638576115755)) (node (lf 14698569875) (lf 1103473178103300116) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 675616912738271244) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1515671) (lf 837755301054070812) (lf 7969930297422576746566) (lf 1515671)) (node (lf 13624713411) (lf 8412580091001303466042) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 1103509463061299236) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 7453340371076686266388) (lf 3227927) (lf 3227927))) (node (node (lf 1581215) (lf 125357748158536) (lf 1581215) (lf 1581215)) (node (lf 57730333745221) (lf 981894678385999944) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777063) (lf 138003206307928) (lf 131407277777063) (lf 131407277777063)) (node (lf 85771235541020) (lf 7453232287984164061210) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 581639) (lf 128652189450292) (lf 111063023042602) (lf 581639)) (node (lf 4228243495) (lf 864793387331960884) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 1130494775062216712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 6979977264) (lf 7231871349203642138632) (lf 6979977264) (lf 6979977264))) (node (node (lf 1187857) (lf 1026940571136852058) (lf 909835988728627270) (lf 1187857)) (node (lf 12685107357) (lf 1008911876090232886) (lf 12685107357) (lf 12685107357)) (node (lf 7986733079) (lf 1130494776001740822) (lf 7986733079) (lf 7986733079)) (node (lf 2105533) (lf 882782497342308364) (lf 2105533) (lf 2105533))) (node (node (lf 32437673615379) (lf 136350985551916) (lf 32437673615379) (lf 32437673615379)) (node (lf 97926090784102505085681668) (lf 8634112156672061128762) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1130517866820010022) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 7453178242589612261398) (lf 3162411) (lf 3162411))) (node (node (lf 6644129827) (lf 15704342612) (lf 6644129827) (lf 6644129827)) (node (lf 119310502125705) (lf 1117004865827668044) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032805) (lf 1130534361105285182) (lf 8121032805) (lf 8121032805)) (node (lf 11543863340) (lf 7674728324857902694426) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 286739) (lf 15301959780) (lf 909828290805055524) (lf 286739)) (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1053965465221333076) (lf 58829979639883) (lf 58829979639883)) (node (lf 60480320978986) (lf 1130534361642156102) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1269899) (lf 981886979388424203) (lf 909828291610361904) (lf 1269899)) (node (lf 105564995960976) (lf 1117002666804314164) (lf 105564995960976) (lf 105564995960976)) (node (lf 1071971074416656582) (lf 1103509461182251016) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859795) (lf 1071957875511640072) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 7453367415764194721854) (lf 1812127763)) (node (lf 864796144299262110) (lf 119852807913526) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909905947) (lf 134702523695130) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 7969885229540465754124) (lf 3162371) (lf 3162371))) (node (node (lf 10537361557) (lf 14630469686) (lf 10537361557) (lf 10537361557)) (node (lf 6912811079) (lf 8265123235300205346880) (lf 6912811079) (lf 6912811079)) (node (lf 57181383442500) (lf 16442441770) (lf 57181383442500) (lf 57181383442500)) (node (lf 3293511) (lf 101165136855062) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 900814492802809900) (lf 855785095410728998) (lf 1335443)) (node (lf 1417261) (lf 8043645201829859950636) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 1026940570264436826) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906480301) (lf 1130534362313244752) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1008916277022687304) (lf 7969885249331675054128) (lf 112711552966797)) (node (lf 34638307680295) (lf 1035947767908483124) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322158224) (lf 1103490769752735756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 8560181037701221892104) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 125354795368476) (lf 7674755369545411149892) (lf 10182981046450943836164)) (node (lf 17248559289) (lf 1053967664244621366) (lf 17248559289) (lf 17248559289)) (node (lf 15101305037) (lf 1103478676735262756) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 7453232284685629177876) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 112163071557696) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 8043699260418551283784) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616163) (lf 138000521216048) (lf 61029942616163) (lf 61029942616163)) (node (lf 3342703) (lf 7969903249436533407766) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074084997) (lf 94567329153068) (lf 8560181054193896308774) (lf 11074084997)) (node (lf 1062946280693858444) (lf 1008900882987483180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 1053967665586847844) (lf 112713566560397) (lf 112713566560397)) (node (lf 1076488969238724782) (lf 666607517949919240) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433745) (lf 119856096297044) (lf 909831590682116158) (lf 1433745)) (node (lf 34088820293674) (lf 918836583665713206) (lf 34088820293674) (lf 34088820293674)) (node (lf 48384216547348) (lf 1130500273425743892) (lf 48384216547348) (lf 48384216547348)) (node (lf 9187586568371679461560) (lf 693631311247785996) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220745) (lf 8486511165991677591580) (lf 8560262136579375169606) (lf 1220745)) (node (lf 14161600707) (lf 864793391492759610) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1103478676869480486) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7453376399873705295892) (lf 3195163) (lf 3195163))) (node (node (lf 1581213) (lf 13690896460) (lf 1581213) (lf 1581213)) (node (lf 48933703852041) (lf 8486529204579442917448) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394310) (lf 138004682702958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 918820090991050763) (lf 936833390257455130) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1630343) (lf 102258474139659) (lf 909831583300042794) (lf 1630343)) (node (lf 12819243183) (lf 102263037575220) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 134702523547656) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 909801896485928968) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 1117012563684425818) (lf 1044943977549987910) (lf 3288473609)) (node (lf 1564735) (lf 1116998268757737526) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 134702523662358) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 76972122521612) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897477251082) (lf 12885426228) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907571876035) (lf 7527172407557188288576) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181492323) (lf 1103509463195516966) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7969732112650693017622) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 126458467762266) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 9150566957436944203852) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835916005) (lf 1130517868833275972) (lf 136904835916005) (lf 136904835916005)) (node (lf 1105974) (lf 7969903251635556663322) (lf 1105974) (lf 1105974))))) (node (node (node (node (lf 1106053) (lf 15704612970) (lf 1071957877390688292) (lf 1106053)) (node (lf 10847144912193109417990) (lf 900814488306352172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 1117018059967332436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407546245323) (lf 1130522267282505802) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 42334217707533) (lf 102263642112058) (lf 1044936280431722544) (lf 42334217707533)) (node (lf 3959857203) (lf 1008918473160097844) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 1130485979237498892) (lf 5436448841) (lf 5436448841)) (node (lf 2040053) (lf 7674701293364533772296) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 126453166358630) (lf 7969885257028256448574) (lf 14161191059)) (node (lf 4362584112) (lf 128649974677558) (lf 4362584112) (lf 4362584112)) (node (lf 51683154083866) (lf 1130512368456482842) (lf 51683154083866) (lf 51683154083866)) (node (lf 3252619) (lf 909804096851623948) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 15704342582) (lf 86322065875085) (lf 86322065875085)) (node (lf 6912860231) (lf 8412724209487914467392) (lf 6912860231) (lf 6912860231)) (node (lf 128108474425541) (lf 138004682096682) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293515) (lf 7453340372176197894166) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 94563637493771) (lf 936849888703545382) (lf 1089541)) (node (lf 26941055082509) (lf 918828890439909420) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1053962168028708954) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 1103512765085892696) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980976582794) (lf 109960223506504) (lf 7674755358550294872112) (lf 7527046286980976582794)) (node (lf 65425170161703) (lf 1035951066443415604) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 1103496267310956556) (lf 6107603027) (lf 6107603027)) (node (lf 8121139304) (lf 8781559980984648679432) (lf 8121139304) (lf 8121139304))) (node (node (lf 1237015) (lf 9150359765465805717532) (lf 8560226106682844512324) (lf 1237015)) (node (lf 4765294659) (lf 1117021358502264886) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 1103490771363348516) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535))) (node (node (lf 1302679) (lf 125357211287616) (lf 1302679) (lf 1302679)) (node (lf 57729796874311) (lf 981894675970031688) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808365639) (lf 134702926594110) (lf 61029808365639) (lf 61029808365639)) (node (lf 1105931) (lf 972859989193064470) (lf 1105931) (lf 1105931)))) (node (node (node (lf 13221601413) (lf 109960223064116) (lf 8560199068592405823526) (lf 13221601413)) (node (lf 1433647) (lf 105557411676212) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1117021358905032810) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944145) (lf 7453160220494521352200) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695883) (lf 123154631229524) (lf 1044939579503476798) (lf 1695883)) (node (lf 855787295844221082) (lf 1035930175722176566) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7986733145) (lf 1103490770289606676) (lf 7986733145) (lf 7986733145)) (node (lf 2056379) (lf 7010501415318493364236) (lf 2056379) (lf 2056379))) (node (node (lf 1515657) (lf 105564659515436) (lf 8560262142076933308496) (lf 1515657)) (node (lf 1613893) (lf 918836587021303866) (lf 1613893) (lf 1613893)) (node (lf 6510329936) (lf 1130507971215212582) (lf 6510329936) (lf 6510329936)) (node (lf 3195173) (lf 7674755343157132083220) (lf 3195173) (lf 3195173))) (node (node (lf 1843345) (lf 126457528238156) (lf 1843345) (lf 1843345)) (node (lf 114912455614661) (lf 1035937873914544200) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 1130512370872401982) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 981870490002604060) (lf 882806692369694746) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 9740205138888510980100) (lf 119855827861558) (lf 909834881834975274) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 981890277923356724) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 7453277314084833198088) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 1026943869671735392) (lf 111063023206474) (lf 1187981)) (node (lf 69823216705591) (lf 1008916274136809526) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120967257) (lf 1103490770423824406) (lf 8120967257) (lf 8120967257)) (node (lf 69826975227999) (lf 7969786150348663422988) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102814874558611) (lf 14630469684) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571875973) (lf 900825487046672448) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 134701985955882) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 909809593067323414) (lf 3309873) (lf 3309873))) (node (node (lf 29140078338053) (lf 125359358771296) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668971721) (lf 1026932873683042380) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 1103509465208782916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 12886040640) (lf 7453232293481722200100) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 1597573) (lf 1106046) (lf 7453376408669798318116) (lf 1597573)) (node (lf 126455045701766) (lf 1053936877918650412) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410282221763) (lf 128651317035092) (lf 120410282221763) (lf 120410282221763)) (node (lf 1126030764565946570) (lf 1103512764146368586) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 81000833945388945089052676) (lf 981890277923356679) (lf 855780692532379696) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 112158642372660) (lf 3959840787) (lf 3959840787)) (node (lf 114912858317001) (lf 1130494775330652172) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 7674728314962298044424) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 128652189614186) (lf 8560199081786545356862) (lf 14161240211)) (node (lf 532528) (lf 1053962166686400566) (lf 532528) (lf 532528)) (node (lf 1126020867820241098) (lf 1130522264061280282) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3350935) (lf 8781623033578455236620) (lf 3350935) (lf 3350935))) (node (node (lf 12684861581) (lf 12482936890) (lf 12684861581) (lf 12684861581)) (node (lf 127007486189767) (lf 1008911878103760960) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 1103490772168654896) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277145) (lf 7453367393773962166294) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 1026915282100977708) (lf 1071957877524906022) (lf 4630585349)) (node (lf 26391299260428) (lf 94566456393772) (lf 26391299260428) (lf 26391299260428)) (node (lf 360330306353922060) (lf 8634112177562782056544) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 69826438324303) (lf 1103512766159634536) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385041) (lf 1008918473160097803) (lf 7969930285327948841008) (lf 385041)) (node (lf 531454995955236886) (lf 125352782102580) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 680003) (lf 1103509461450686476) (lf 680003) (lf 680003)) (node (lf 141303956299993) (lf 972852292611670024) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10134659209) (lf 1026906483658768412) (lf 8781623064364780814404) (lf 10134659209)) (node (lf 5570650179) (lf 7527136375461634375738) (lf 5570650179) (lf 5570650179)) (node (lf 69825498701903) (lf 1130517866685792292) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 12885934144) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 109959619182664) (lf 57729259986953) (lf 57729259986953)) (node (lf 4353927054535982596166) (lf 134703731900490) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 10469212171) (lf 7453223280784909303834) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1105927) (lf 112159514787892) (lf 855780690384781354) (lf 1105927)) (node (lf 7449485359) (lf 119852807667764) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 1130485978969063432) (lf 130305886822541) (lf 130305886822541)) (node (lf 7382827088) (lf 7453178234893030866952) (lf 7382827088) (lf 7382827088))) (node (node (lf 1433759) (lf 136348770959444) (lf 936856486981271620) (lf 1433759)) (node (lf 1126003273486450842) (lf 900825483422728246) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6376022087) (lf 1103509461987557396) (lf 6376022087) (lf 6376022087)) (node (lf 2056381) (lf 7453232280287582666764) (lf 2056381) (lf 2056381))) (node (node (lf 972878684649324680) (lf 123156845821996) (lf 1071975465952723032) (lf 972878684649324680)) (node (lf 46734412161093) (lf 8634058113476532584506) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 1130512369261789222) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 936830092662407188) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 14630469716) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 981896874993287244) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500755045) (lf 1130522266477199422) (lf 66527500755045) (lf 66527500755045)) (node (lf 1053928084040663068) (lf 101165405290522) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 13490069641) (lf 123154631229494) (lf 972886377069330474) (lf 13490069641)) (node (lf 3288702993) (lf 1053947873035026484) (lf 3288702993) (lf 3288702993)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 855785093397463048) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 1053965467436007520) (lf 1071971072872398928) (lf 11879456905)) (node (lf 96114251527134608856825886) (lf 112155823800374) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 66526426865737) (lf 1103500666028621846) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826908110942) (lf 909828289194442764) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 8043492070650799079562) (lf 15704342580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412634141899923931268) (lf 8412634137495366893632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 138001460477994) (lf 15772475619) (lf 15772475619)) (node (lf 3309887) (lf 7969786155846221561878) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565667) (lf 15033417824) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769540) (lf 1053954471447314508) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080093896) (lf 1130514570432561222) (lf 136355080093896) (lf 136355080093896)) (node (lf 13691347020) (lf 828759099465662500) (lf 13691347020) (lf 13691347020)))))) (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 855785095276511268) (lf 286725)) (node (lf 125355399856260) (lf 128658296356966) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443753096) (lf 1117012562409111636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 61030076604459) (lf 138001997611078) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 918836583665713163) (lf 855785096081817648) (lf 352267)) (node (lf 105564995961004) (lf 981894675969933364) (lf 105564995961004) (lf 105564995961004)) (node (lf 13893198023) (lf 1130522262853320712) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 972878683709308936) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 123153758814219) (lf 130854232637534) (lf 1204243)) (node (lf 864796144299262110) (lf 1053954470104891446) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16711885001) (lf 1130494776270176282) (lf 16711885001) (lf 16711885001)) (node (lf 17249018049) (lf 7453367388276404027404) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 13422362678) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435608825923) (lf 1035933474257272896) (lf 43435608825923) (lf 43435608825923)) (node (lf 1876069) (lf 138002265882666) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 909828289865531414) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 94567328563244) (lf 909818389160345638) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1026915279751790636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726061) (lf 1103509466014089296) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 1053947873035026443) (lf 7674728336952530599984) (lf 95118293049477)) (node (lf 3557179412) (lf 136347495596084) (lf 3557179412) (lf 3557179412)) (node (lf 8265082710607389065360) (lf 134702523580428) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800631) (lf 7674737322161552801800) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 105563585773596) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 12953559225) (lf 1117015860944044086) (lf 12953559225) (lf 12953559225)) (node (lf 15101305051) (lf 1130494776941264932) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 7453178241490100633620) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 1053947874377547840) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074083391570215076) (lf 1130517867491098672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162479) (lf 7969885235038023893014) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 7453376409769309945894) (lf 4630814725)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301387) (lf 8634112179761805312100) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411994799) (lf 828743704423596040) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 1117004867103031372) (lf 8781623053369664536624) (lf 1187979)) (node (lf 34638576115739) (lf 136347898544180) (lf 34638576115739) (lf 34638576115739)) (node (lf 119860928987282) (lf 1130494775867523092) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360920) (lf 7305586270103599759372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1777815) (lf 8486367050803601473564) (lf 936857580453101638) (lf 1777815)) (node (lf 14161584323) (lf 8486367067296275890234) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451359) (lf 1103512761596231716) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079))) (node (node (lf 1843359) (lf 126457259802696) (lf 1843359) (lf 1843359)) (node (lf 48933166948361) (lf 8634085142770878251080) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805324288199) (lf 16845832286) (lf 135805324288199) (lf 135805324288199)) (node (lf 837755296490422283) (lf 101165404864538) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1122439) (lf 136348770959412) (lf 114361557975082) (lf 1122439)) (node (lf 7449468967) (lf 1026922976333217844) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 137997836435464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 7305658325498614562824) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1053962168901124186) (lf 936857586492899398) (lf 1140957193)) (node (lf 12953559213) (lf 1026926274868150326) (lf 12953559213) (lf 12953559213)) (node (lf 7986536471) (lf 137998775959574) (lf 7986536471) (lf 7986536471)) (node (lf 2007277) (lf 891789696731267084) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 11543756844) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681079912863791333380) (lf 1035930177333149754) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1103500667102363686) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 738672805079711766) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 16643981396) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 112158642438220) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258185) (lf 1103490773510832196) (lf 7047258185) (lf 7047258185)) (node (lf 1105972) (lf 7453376403172240179226) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 548883) (lf 15436144742) (lf 936849888569327652) (lf 548883)) (node (lf 10846928735012479320070) (lf 15704506474) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1117015860944044116) (lf 58829979607107) (lf 58829979607107)) (node (lf 60480320782378) (lf 1103496271471706186) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1663115) (lf 981886982677020730) (lf 936849889374634032) (lf 1663115)) (node (lf 105564995944592) (lf 109959619084340) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 1130531058946473992) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7231979435594699227144) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 125352782102539) (lf 7674728344649111994430) (lf 3422773267)) (node (lf 105565935485086) (lf 123151745450038) (lf 105565935485086) (lf 105565935485086)) (node (lf 52232909840411) (lf 138001058578458) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 891789698342109196) (lf 3187075) (lf 3187075))) (node (node (lf 10537361549) (lf 15033172022) (lf 10537361549) (lf 10537361549)) (node (lf 5302181955) (lf 8486484164185122619456) (lf 5302181955) (lf 5302181955)) (node (lf 57181383442468) (lf 16845094954) (lf 57181383442468) (lf 57181383442468)) (node (lf 3342663) (lf 1044936278686892054) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 918828887084204043) (lf 882806693175001126) (lf 1597587)) (node (lf 26941055131685) (lf 8633941012189639344172) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 8634112174264247173210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 134704670687320) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 1035937874786959432) (lf 891809489551409200) (lf 6346382602072256233604)) (node (lf 34638307680279) (lf 1053962166686400564) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008921229187940496) (lf 1130512367516958732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16645021926) (lf 7674755336560062316552) (lf 16645021926) (lf 16645021926))) (node (node (lf 10537312403) (lf 126454307012636) (lf 7969903274725300846660) (lf 10537312403)) (node (lf 17248559281) (lf 125352782102582) (lf 17248559281) (lf 17248559281)) (node (lf 15101304989) (lf 134702523777060) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 855765297221943316) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 12885590080) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 8265060189303468556360) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 1103509463866605616) (lf 61029942616135) (lf 61029942616135)) (node (lf 3252619) (lf 909809594409762838) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 102258474123275) (lf 7674755353052736733222) (lf 13221568645)) (node (lf 1062952877965025420) (lf 1026915281496997932) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793849485) (lf 9150639029324633423974) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407344681134) (lf 828744803935240200) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1695889) (lf 123151745449991) (lf 936853188446388286) (lf 1695889)) (node (lf 34088820228122) (lf 981886979388424246) (lf 34088820228122) (lf 34088820228122)) (node (lf 46734747664404) (lf 134702523645972) (lf 46734747664404) (lf 46734747664404)) (node (lf 9445854496202495295672) (lf 6493947545257412608012) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1515669) (lf 1035913684658733084) (lf 1044943972181196870) (lf 1515669)) (node (lf 15235342531) (lf 8043681238323460374586) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 1130500274633703462) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 7674737328758622568468) (lf 3244315) (lf 3244315))) (node (node (lf 1843357) (lf 119860458373196) (lf 1843357) (lf 1843357)) (node (lf 57729796874249) (lf 9150611991234194735176) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 1103489673596534846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 918820095219302428) (lf 7010555466210603302938) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1122313) (lf 102263909990454) (lf 936853181466918954) (lf 1122313)) (node (lf 16040468655) (lf 900825483422728244) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 138001058430984) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 828759097586614280) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 119855223881739) (lf 1071965575314260038) (lf 5435957257)) (node (lf 35738356244535) (lf 105561572507702) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385289) (lf 138001058545686) (lf 5973385289) (lf 5973385289)) (node (lf 1941693) (lf 1071933684510441484) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897410068490) (lf 13422362676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 900825484228100160) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 1130531060959739942) (lf 6913024067) (lf 6913024067)) (node (lf 3326251) (lf 828753600967917590) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 128657491050586) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 981896877409255500) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608659657) (lf 1103500669115629636) (lf 128108608659657) (lf 128108608659657)) (node (lf 1138742) (lf 747687700915863588) (lf 1138742) (lf 1138742))))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 7453340379872779288612) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 94563637559340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1053968763756265556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 134703731163210) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 24740957888517) (lf 102263037575179) (lf 1071957878195994672) (lf 24740957888517)) (node (lf 3557187603) (lf 1035940071326974004) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 1130488178260787212) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 7969849198544423469064) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1117021359777448042) (lf 891817186132803646) (lf 10403111059)) (node (lf 4362584112) (lf 8456405046) (lf 4362584112) (lf 4362584112)) (node (lf 51683154018330) (lf 1103492969715548186) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260675) (lf 8781559983183671934988) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 16643981366) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425509) (lf 134702523875376) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 7969849206241004863510) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 94567328809004) (lf 972878685722574886) (lf 872488965)) (node (lf 26391299309604) (lf 1008900880974118956) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 1117012562812010586) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 1130534362850115672) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980775231620) (lf 112159514853452) (lf 7969903263730184568880) (lf 7527046286980775231620)) (node (lf 65425170161687) (lf 1053965465221333044) (lf 65425170161687) (lf 65425170161687)) (node (lf 5704933443) (lf 1130517865075179532) (lf 5704933443) (lf 5704933443)) (node (lf 8121139288) (lf 7969930263337716285448) (lf 8121139288) (lf 8121139288))) (node (node (lf 10256632915856606773254) (lf 1026906483658752028) (lf 8781587035567761784900) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 128651317035062) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034719) (lf 1103492970386636836) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244303) (lf 855785094202769428) (lf 3244303) (lf 3244303))) (node (node (lf 1564831) (lf 126456722931776) (lf 1564831) (lf 1564831)) (node (lf 44535120453641) (lf 1008916274136907848) (lf 44535120453641) (lf 44535120453641)) (node (lf 56631493189671) (lf 138001461477438) (lf 56631493189671) (lf 56631493189671)) (node (lf 9328574471) (lf 8560262110191096102934) (lf 9328574471) (lf 9328574471)))) (node (node (node (lf 11074183301) (lf 109955995041803) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 3288719403) (lf 109955995058228) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 1103458883646619656) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944113) (lf 7969669054559328321544) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302663) (lf 126453166162004) (lf 1071961177267748926) (lf 1302663)) (node (lf 1126004373065261234) (lf 1053944574500094006) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376071191) (lf 1130512368053829652) (lf 6376071191) (lf 6376071191)) (node (lf 2105595) (lf 747674506776330252) (lf 2105595) (lf 2105595))) (node (node (lf 1777801) (lf 112161729380396) (lf 1071971067906211920) (lf 1777801)) (node (lf 42336097181763) (lf 102263037788218) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510280784) (lf 1103489671985922086) (lf 6510280784) (lf 6510280784)) (node (lf 3309861) (lf 7969903248337021779988) (lf 3309861) (lf 3309861))) (node (node (lf 1843393) (lf 128656551526476) (lf 1843393) (lf 1843393)) (node (lf 119310502125765) (lf 9150639012831959007304) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870067985174806694) (lf 1103492972131467326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008892084880637963) (lf 891813891624452122) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1188989884648439812) (lf 119856096297014) (lf 936856480001851434) (lf 1188989884648439812)) (node (lf 1071961176731410598) (lf 1008911876090232884) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989323) (lf 1130511267736879112) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 7674638242969750470664) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 972891881070067792) (lf 11879456909)) (node (lf 69823216672815) (lf 1035937872303685686) (lf 69823216672815) (lf 69823216672815)) (node (lf 8120901705) (lf 1130512368188047382) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227967) (lf 8781442889593360089100) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 120407060603027) (lf 15033172020) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 918839882737614912) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 138000520839210) (lf 15772459235) (lf 15772459235)) (node (lf 3211583) (lf 828759098526138390) (lf 3211583) (lf 3211583))) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013001) (lf 9150621000632472748108) (lf 119311039013001) (lf 119311039013001)) (node (lf 136355080093924) (lf 1103512763743715396) (lf 136355080093924) (lf 136355080093924)) (node (lf 13422878792) (lf 855774093314965540) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 1138823) (lf 1032203) (lf 7674737337554715590692) (lf 1138823)) (node (lf 126455515504774) (lf 1116987273641361452) (lf 126455515504774) (lf 126455515504774)) (node (lf 129206375243971) (lf 136347898544212) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126029664987136202) (lf 1130534361910591562) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 81000834017446539126980612) (lf 981890277923356683) (lf 8560145030894435418160) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 119852807913524) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 134699569987596) (lf 123709085573321) (lf 123709085573321)) (node (lf 991351) (lf 7969876220142187741192) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 136348771008632) (lf 7969930293024530235454) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 1117012562409111606) (lf 106115691389105) (lf 106115691389105)) (node (lf 1126020867820241050) (lf 137999044821018) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3178761) (lf 7231799298206673846292) (lf 3178761) (lf 3178761))) (node (node (lf 14832345229) (lf 119859250413626) (lf 14832345229) (lf 14832345229)) (node (lf 927851487757353094) (lf 8634103152771341254720) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130307497435301) (lf 1130512369932877872) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 7674728322658879438870) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 1026915279751708683) (lf 7453340380972290916390) (lf 1409392645)) (node (lf 97318390243469) (lf 8265123224305089069100) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985633099788) (lf 1035951068054077536) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826438324271) (lf 1130534363923857512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 385055) (lf 1008918476045942860) (lf 8560226095687728234544) (lf 385055)) (node (lf 16711688377) (lf 1053968763756265524) (lf 16711688377) (lf 16711688377)) (node (lf 6107586627) (lf 1103512759985618956) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456441) (lf 8560262102494514708488) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376981) (lf 1035913683047727132) (lf 7969903275824812474438) (lf 12416376981)) (node (lf 6644392003) (lf 864793388674187322) (lf 6644392003) (lf 6644392003)) (node (lf 69825498701855) (lf 1103500666968145956) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178773) (lf 972878684514615316) (lf 3178773) (lf 3178773))) (node (node (lf 1302685) (lf 112163608428616) (lf 1302685) (lf 1302685)) (node (lf 48933703852101) (lf 8265123239698251857992) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643271) (lf 138002266783818) (lf 128108608643271) (lf 128108608643271)) (node (lf 10470121500) (lf 8560027925209495666714) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 73735) (lf 5637570571) (lf 909823886718533674) (lf 73735)) (node (lf 3154468903) (lf 125351036895284) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 1130488177992351752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7382827056) (lf 7674539163777948139528) (lf 7382827056) (lf 7382827056))) (node (node (lf 1695903) (lf 8456405003) (lf 972885284000301124) (lf 1695903)) (node (lf 1126004372998078618) (lf 918839882200645686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376022039) (lf 1130531059751780372) (lf 6376022039) (lf 6376022039)) (node (lf 2105589) (lf 7969741114352389636108) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 981886981804605498) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821465) (lf 1103492970520854566) (lf 17248821465) (lf 17248821465)) (node (lf 3260711) (lf 972858889681436692) (lf 3260711) (lf 3260711))) (node (node (lf 2885984291) (lf 15033172052) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 1008918473160163404) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498697) (lf 138001460740158) (lf 57731273498697) (lf 57731273498697)) (node (lf 1116978478823964700) (lf 7453340374375221149722) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 900799099506311300) (lf 126453166161974) (lf 936859778536783914) (lf 900799099506311300)) (node (lf 11215908654132681342992) (lf 1116998268757737524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 882806691161735176) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 1117015860944044039) (lf 118759604600920) (lf 14026940553)) (node (lf 96114251527134608588390430) (lf 981896874993221686) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526963769417) (lf 134700241502230) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826908110910) (lf 936849886958714892) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 8043618172539944263818) (lf 16643981364) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1026930679425286276) (lf 8486421113790339317824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007363) (lf 138001863180330) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 792716004097916950) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 126459138850916) (lf 125905692565637) (lf 125905692565637)) (node (lf 7969930299079227113608) (lf 1117004866230616140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355080077512) (lf 1103496271203270726) (lf 136355080077512) (lf 136355080077512)) (node (lf 1106004) (lf 7010555471708161441828) (lf 1106004) (lf 1106004)))))) (node (node (node (node (node (lf 548869) (lf 15033524320) (lf 882806693040783396) (lf 548869)) (node (lf 1026915284114751620) (lf 136354877866086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 119855223881812) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 1103509465343000646) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 918836587893719098) (lf 882806693846089776) (lf 614411)) (node (lf 97318457409680) (lf 1008916274136809524) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714443) (lf 134699301978120) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 101164197330952) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 123154631475296) (lf 1071984267011932264) (lf 1543675923)) (node (lf 105565935583406) (lf 1117004865827602486) (lf 105565935583406) (lf 105565935583406)) (node (lf 136354476007624) (lf 137999044395034) (lf 136354476007624) (lf 136354476007624)) (node (lf 17248821441) (lf 7453376395475658784780) (lf 17248821441) (lf 17248821441))) (node (node (lf 1946370060) (lf 13690830902) (lf 1946370060) (lf 1946370060)) (node (lf 56629748359235) (lf 1053947873035190336) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139264549) (lf 138002668585002) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211591) (lf 936849887629803542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 837764092583575563) (lf 828759099599880230) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 1035922479140749356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 1008926171754922074) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 1130531063778312272) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 105562176995392) (lf 7969876242132420296752) (lf 112710479093893)) (node (lf 29140413874196) (lf 8456405044) (lf 29140413874196) (lf 29140413874196)) (node (lf 941365585509941392) (lf 138001058463756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 7969885227341442498568) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 109961632350236) (lf 891820484667686980) (lf 46732801122309)) (node (lf 12953559217) (lf 123153758814262) (lf 12953559217) (lf 12953559217)) (node (lf 14832853197) (lf 134701180600356) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 7453223277486374420500) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 12483280954) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1116998269160849472) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 1103500667773452336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3285391) (lf 8560181045397803286550) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 94567060717612) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 846773498580074636) (lf 8634085127377715462188) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306155323595) (lf 9150621013826612281444) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877774) (lf 7453151213295266594824) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1187975) (lf 112158642372619) (lf 882809992917844030) (lf 1187975)) (node (lf 34638576050203) (lf 864793387331960886) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972254741) (lf 134700106858516) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812360888) (lf 7453160222693544607756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416376969) (lf 864776898818342940) (lf 8560226107782356140102) (lf 12416376969)) (node (lf 15235326147) (lf 8633941019886220738618) (lf 15235326147) (lf 15235326147)) (node (lf 8523603999) (lf 1130534359360454692) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 7453367392674450538516) (lf 3293463) (lf 3293463))) (node (node (lf 15101075615) (lf 136352864600136) (lf 15101075615) (lf 15101075615)) (node (lf 57729259970569) (lf 9150593976835685220424) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608413863) (lf 134705745166440) (lf 128108608413863) (lf 128108608413863)) (node (lf 900805692213133323) (lf 855768595756826650) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 1237127) (lf 8456142859) (lf 12348801066) (lf 1237127)) (node (lf 7449600047) (lf 1035930175722176564) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 1103478674856214536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 7453232278088559411208) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1117012562409111559) (lf 972886383511928902) (lf 3288473613)) (node (lf 12953559197) (lf 1035933474257109046) (lf 12953559197) (lf 12953559197)) (node (lf 531476438982475846) (lf 1103478675795738646) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 2007261) (lf 909804095509184524) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 442420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681115941660810297348) (lf 1053944575842664506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 1130522264866586662) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 7305649325995941199894) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 1032276) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013061) (lf 8486484170782192386124) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032777) (lf 1130512371275055172) (lf 8121032777) (lf 8121032777)) (node (lf 425995) (lf 7969885237237047148570) (lf 425995) (lf 425995))))) (node (node (node (node (lf 548899) (lf 15435874315) (lf 972878685588357156) (lf 548899)) (node (lf 10847144907794593103878) (lf 16644030584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 123153758814292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830449360938) (lf 1130517869235929162) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1155085) (lf 1053944574500093963) (lf 972878686393663536) (lf 1155085)) (node (lf 1466419) (lf 112155823800372) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1103512759717183496) (lf 5436465225) (lf 5436465225)) (node (lf 1728691) (lf 7305766411889671651336) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1117019160754192486) (lf 7969876249829001691198) (lf 5570256915)) (node (lf 105015844126878) (lf 125351037141046) (lf 105015844126878) (lf 105015844126878)) (node (lf 50033349713947) (lf 1130507970409906202) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 7674755338759085572108) (lf 3195139) (lf 3195139))) (node (node (lf 12684861595) (lf 15301640246) (lf 12684861595) (lf 12684861595)) (node (lf 56630151012419) (lf 8634058116775067467840) (lf 56630151012419) (lf 56630151012419)) (node (lf 55531914428452) (lf 134705744511018) (lf 55531914428452) (lf 55531914428452)) (node (lf 3162443) (lf 1071957876451164182) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 918828891312324652) (lf 891813892429758502) (lf 1597603)) (node (lf 26941055131661) (lf 7527172396562072010796) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1035947769519194202) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 138003205570648) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 1117002667811340360) (lf 8560181059691454447664) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 1117012562409111604) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1103492968776024076) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7969903241739952013320) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 136349911810076) (lf 7969930296323065118788) (lf 10537312389)) (node (lf 9445602264933595545776) (lf 1053968763756265526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832738461) (lf 1130507971080994852) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 909808493555695636) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 119859653066816) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 8486421118188385828936) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 1103512762401538096) (lf 61029942616103) (lf 61029942616103)) (node (lf 3187075) (lf 7969930271034297679894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 105557411659787) (lf 7969903258232626429990) (lf 10000375941)) (node (lf 1062952877763625100) (lf 1035922480751755308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301381) (lf 1053968765098475622) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407076245678) (lf 7231799291609604079624) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302667) (lf 123154362794068) (lf 972881985465417790) (lf 1302667)) (node (lf 32438948806682) (lf 1008908577555300406) (lf 32438948806682) (lf 32438948806682)) (node (lf 48384216432660) (lf 138001058529300) (lf 48384216432660) (lf 48384216432660)) (node (lf 2056427) (lf 828747003226963980) (lf 2056427) (lf 2056427))) (node (node (lf 1777813) (lf 11543150636) (lf 972888576495386698) (lf 1777813)) (node (lf 14161633475) (lf 8486403096093294919738) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901328) (lf 134702523793446) (lf 53332622901328) (lf 53332622901328)) (node (lf 3277083) (lf 7969885233938512265236) (lf 3277083) (lf 3277083))) (node (node (lf 15100780689) (lf 123158993305676) (lf 15100780689) (lf 15100780689)) (node (lf 57730333745161) (lf 8634112164368642523208) (lf 57730333745161) (lf 57730333745161)) (node (lf 8781695141208057757862) (lf 1130511271360757822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 85767544340491) (lf 7453277323980437848090) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 1188959098322862084) (lf 112159514787894) (lf 104459913379882) (lf 1188959098322862084)) (node (lf 12819226791) (lf 918839882200645684) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 1103486371437723656) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 7231916385199915925512) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 119856096591962) (lf 936859785516154954) (lf 5436219409)) (node (lf 69823350956091) (lf 918844280247222326) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901717) (lf 1130507970141470742) (lf 8120901717) (lf 8120901717)) (node (lf 1810621) (lf 7010555458514021908492) (lf 1810621) (lf 1810621))) (node (node (lf 102815008792731) (lf 13690830900) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840344261) (lf 8043681241621995257920) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459523) (lf 1103512761730449446) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 7453232285785140805654) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 9150593979034708475980) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 134703328510020) (lf 136904835915977) (lf 136904835915977)) (node (lf 12483387450) (lf 828753601907441700) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 1204357) (lf 16643981323) (lf 7674701308757696561188) (lf 1204357)) (node (lf 95668720124038) (lf 981879282806980652) (lf 95668720124038) (lf 95668720124038)) (node (lf 113813212455107) (lf 126452293746772) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444023324234498250) (lf 138002266046538) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 42334217805837) (lf 102263910547514) (lf 7453340386469849055280) (lf 42334217805837)) (node (lf 3959873587) (lf 1053954470104891444) (lf 3959873587) (lf 3959873587)) (node (lf 6510223433) (lf 1103472078054785036) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 128651921178730) (lf 7674755366246876266558) (lf 12013723795)) (node (lf 532542) (lf 1008926169741606966) (lf 532542) (lf 532542)) (node (lf 50033282596890) (lf 1130514567479771162) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293443) (lf 7969930265536739541004) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 1032246) (lf 10537312397) (lf 10537312397)) (node (lf 113812943986883) (lf 8634085138372831739968) (lf 113812943986883) (lf 113812943986883)) (node (lf 125909316706469) (lf 1130507971886301232) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 855766398881218582) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 101166210596902) (lf 1409359877)) (node (lf 26391299309580) (lf 1053936877918912556) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388872717) (lf 9150612004428334268512) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 134705744511070) (lf 8523735143) (lf 8523735143))) (node (node (lf 139275) (lf 981896874993221643) (lf 909823888060923952) (lf 139275)) (node (lf 531458844581576742) (lf 1117015860944044084) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 5704933395) (lf 1103500665357533196) (lf 5704933395) (lf 5704933395)) (node (lf 8121024600) (lf 936823495592640520) (lf 8121024600) (lf 8121024600))) (node (node (lf 86871553228934) (lf 837755296490635292) (lf 972885277960503364) (lf 86871553228934)) (node (lf 5033746499) (lf 136347898544182) (lf 5033746499) (lf 5033746499)) (node (lf 8523620447) (lf 1130514568150859812) (lf 8523620447) (lf 8523620447)) (node (lf 3260687) (lf 891813891221798932) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 128655746220096) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 1053952271081701448) (lf 57730333745223) (lf 57730333745223)) (node (lf 65428391780423) (lf 134703329247300) (lf 65428391780423) (lf 65428391780423)) (node (lf 9060139019) (lf 738675004102967322) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 13221666949) (lf 109960491499572) (lf 972868785286086694) (lf 13221666949)) (node (lf 3288719399) (lf 112155286749236) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 1130480481410842632) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 675614717204676616) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433735) (lf 128649974677515) (lf 891820490707484740) (lf 1433735)) (node (lf 9224227824150620029082) (lf 1116994970222805046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986683975) (lf 1130514567077117972) (lf 7986683975) (lf 7986683975)) (node (lf 2056429) (lf 828753600296828940) (lf 2056429) (lf 2056429))) (node (node (lf 1777849) (lf 11543412780) (lf 8781695128555888640080) (lf 1777849)) (node (lf 46734412128323) (lf 8265123232001670463546) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101305049) (lf 1130511269750145062) (lf 15101305049) (lf 15101305049)) (node (lf 3162407) (lf 909808494898135060) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880251736208) (lf 136353133035596) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 128106595147973) (lf 1053952272424058952) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1130514569895690302) (lf 1908841) (lf 1908841)) (node (lf 1008892087766876188) (lf 909828290133966874) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1188989885118226438) (lf 123154362794038) (lf 972885277557686314) (lf 1188989885118226438)) (node (lf 1450033) (lf 1026926274868150324) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 7969786148149640167432) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1053965467167572064) (lf 114361558089808) (lf 14026940557)) (node (lf 69823216672799) (lf 1053952271081603126) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287332425) (lf 1130514567211335702) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975096895) (lf 882806691430170636) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 120409073885339) (lf 15301640244) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026932878649893058) (lf 8043699256020504772672) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369789635) (lf 16443179050) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 7305703369191469744150) (lf 3244351) (lf 3244351))) (node (node (lf 10773132750418740527108) (lf 128657893703776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107132035209) (lf 1035940072937799756) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 1130534361507938372) (lf 128108541542600) (lf 128108541542600)) (node (lf 13422911560) (lf 891802890870800420) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 1204359) (lf 1138814) (lf 7969885242734605287460) (lf 1204359)) (node (lf 1035923583015338118) (lf 94566456131628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 8412724223781565628506) (lf 129207314784459) (lf 129207314784459)) (node (lf 1126030764498763978) (lf 1130522267685158992) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 81000834017453136398098442) (lf 1008911878707740736) (lf 8781505959779352690736) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 123151745450036) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 137998104870924) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 882780300064096264) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 94568469331996) (lf 972881979425620030) (lf 1220629)) (node (lf 12953575609) (lf 119855223881782) (lf 12953575609) (lf 12953575609)) (node (lf 1126020867820175514) (lf 1103509462390210586) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3211529) (lf 7305586274501646270484) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 123157785346106) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486430125394151096454) (lf 1026926276613275712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 1103492971191943216) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3318163) (lf 7969876227838769135638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1035922481624170540) (lf 7453367402570055188518) (lf 2483134469)) (node (lf 103915728511117) (lf 8634058105779951190060) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336164282380) (lf 9150639026026098540640) (lf 42336164282380) (lf 42336164282380)) (node (lf 69826438291535) (lf 7453115184498247565320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 1026932871938015243) (lf 8781587024572645507120) (lf 647199)) (node (lf 16644571321) (lf 126452293746740) (lf 16644571321) (lf 16644571321)) (node (lf 6107586579) (lf 1130534357749841932) (lf 6107586579) (lf 6107586579)) (node (lf 141303956185305) (lf 8781623031379431981064) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563860629) (lf 85770363125788) (lf 8560199086184591867974) (lf 14563860629)) (node (lf 3615931174303144902723) (lf 8043645209526441345082) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 6376087631) (lf 134701181026340) (lf 6376087631) (lf 6376087631)) (node (lf 3195157) (lf 101165002637332) (lf 3195157) (lf 3195157))) (node (node (lf 12953313437) (lf 13422461000) (lf 12953313437) (lf 12953313437)) (node (lf 57729796874309) (lf 8634058121173113978952) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726957799) (lf 134704134553680) (lf 135805726957799) (lf 135805726957799)) (node (lf 774704907143184412) (lf 747682203357724698) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 188423) (lf 123154362794036) (lf 104465953177642) (lf 188423)) (node (lf 4228243499) (lf 128649974431796) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 1103472077786349576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7382630448) (lf 6493992579054663139336) (lf 7382630448) (lf 7382630448))) (node (node (lf 1695919) (lf 1008926169741606923) (lf 107764488323140) (lf 1695919)) (node (lf 12953559227) (lf 105558753935414) (lf 12953559227) (lf 12953559227)) (node (lf 7986733127) (lf 1130534358286712852) (lf 7986733127) (lf 7986733127)) (node (lf 2105581) (lf 101164465340428) (lf 2105581) (lf 2105581))) (node (node (lf 32437673631771) (lf 126455380754476) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042054213) (lf 1008908579568877626) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821457) (lf 1130514568285077542) (lf 17248821457) (lf 17248821457)) (node (lf 3309863) (lf 693636808805924886) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 15301640276) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 1035940071327039564) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032807) (lf 1103509464806129726) (lf 8121032807) (lf 8121032807)) (node (lf 85771236130844) (lf 8560145018799807512602) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 1138699) (lf 128652189450294) (lf 972888576092618794) (lf 1138699)) (node (lf 106114751783085) (lf 105561572507700) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448523) (lf 1103496267042521096) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 891813890416492552) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 1117015860944044043) (lf 1044953873154637912) (lf 1450129)) (node (lf 96114251522628260181950494) (lf 1008918473160097846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12691900407449987481672) (lf 137998776385558) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826907979838) (lf 972878683977744396) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 8043618171440365453450) (lf 1032244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878448541828) (lf 918839885556187200) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 134703462531114) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 8781442895090918227990) (lf 3178821) (lf 3178821))) (node (node (lf 94569074278532) (lf 128658162139236) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560226109437932765320) (lf 1008926169741606996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 1130517868967493702) (lf 1925227) (lf 1925227)) (node (lf 1138772) (lf 7674638258362913259556) (lf 1138772) (lf 1138772)))))) (node (node (node (node (node (lf 286727) (lf 15301927012) (lf 891813892295540772) (lf 286727)) (node (lf 125355869642884) (lf 15436071014) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 1026943867054456916) (lf 58829979623499) (lf 58829979623499)) (node (lf 60480320979018) (lf 1103512763877933126) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1155211) (lf 102260219002891) (lf 891813893100847152) (lf 1155211)) (node (lf 864788446912544912) (lf 1053952271081603124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 137997836861448) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 1044936277747367944) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 1053967664244621323) (lf 7305793463174249873470) (lf 1812111379)) (node (lf 105565935583390) (lf 112158642372662) (lf 105565935583390) (lf 105565935583390)) (node (lf 1794139) (lf 1130500273828397082) (lf 1794139) (lf 1794139)) (node (lf 141303889002688) (lf 7674737324360576057356) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15944663597068) (lf 688182) (lf 15944663597068) (lf 15944663597068)) (node (lf 56630151028807) (lf 105561572671552) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 138003205521450) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 972878684648833046) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 864785690750451723) (lf 7453277330577507614758) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1053936877918666796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 8634103167064992415834) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906676909) (lf 1103512764549021776) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 981894675969933323) (lf 7453376415266868084784) (lf 112711552835717)) (node (lf 3557064724) (lf 1008926169741606964) (lf 3557064724) (lf 3557064724)) (node (lf 1008921229322190992) (lf 1130507969470382092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974903) (lf 891787499318853640) (lf 974903) (lf 974903))) (node (node (lf 10182836931262867980292) (lf 123155772080156) (lf 8560181070686570725444) (lf 10182836931262867980292)) (node (lf 12953526449) (lf 1035953265466703926) (lf 12953526449) (lf 12953526449)) (node (lf 14832853149) (lf 137999715483684) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 109964048269376) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 918844280784126024) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130522265537675312) (lf 1892455) (lf 1892455)) (node (lf 3309935) (lf 7674755344256643710998) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 94566456066059) (lf 7969885243834116915238) (lf 10000343173)) (node (lf 1062952877965025444) (lf 9150593961442522431532) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912724082829) (lf 1035953267077333092) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 7674512142180183867400) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1302673) (lf 119852807913483) (lf 891817192172601406) (lf 1302673)) (node (lf 32439015923739) (lf 900822184887795766) (lf 32439015923739) (lf 32439015923739)) (node (lf 48384216547396) (lf 137998641741844) (lf 48384216547396) (lf 48384216547396)) (node (lf 9445854497302812229816) (lf 6051225687487578062860) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139159) (lf 8265123215508996046876) (lf 972886377472131142) (lf 14564139159)) (node (lf 13624729795) (lf 9150449853951027707962) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424664121374) (lf 137999849701414) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 882786897133862932) (lf 3162395) (lf 3162395))) (node (node (lf 1286289) (lf 13422805064) (lf 1286289) (lf 1286289)) (node (lf 57730333810761) (lf 1008916276150272072) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 134706147819630) (lf 131407143297191) (lf 131407143297191)) (node (lf 900805696709787676) (lf 909811792090578970) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1368199) (lf 9329164340) (lf 127555697705002) (lf 1368199)) (node (lf 11879702695) (lf 1116994970222805044) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 1130500272620437512) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 882780298319052808) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 108863999950918) (lf 5435957261)) (node (lf 12684992669) (lf 1053947873035026486) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 1130500273559961622) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 972854491231895564) (lf 2007229) (lf 2007229))) (node (node (lf 85232590831888008332066826) (lf 12482723892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115943860034904068) (lf 1116994970625966138) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6778806339) (lf 137999850127398) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 7453223278585886048278) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 125358956118106) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 8634058123372137234508) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 1103496271069052996) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1138740) (lf 7674755346455666966554) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436177510) (lf 101166076379172) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 864785690750517292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 1053967664244621396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245347) (lf 1103500669518282826) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 24740957921293) (lf 1053944576715079738) (lf 101166881685552) (lf 24740957921293)) (node (lf 3691421747) (lf 981896874993221684) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 7453340364479616499720) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 126452293746699) (lf 7453376422963449479230) (lf 10403094675)) (node (lf 1581121) (lf 126450682986550) (lf 1581121) (lf 1581121)) (node (lf 51683154083914) (lf 1130511268944838682) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227907) (lf 7969903243938975268876) (lf 3227907) (lf 3227907))) (node (node (lf 14832345243) (lf 15435874358) (lf 14832345243) (lf 14832345243)) (node (lf 6912794691) (lf 981890280339488832) (lf 6912794691) (lf 6912794691)) (node (lf 57181383196708) (lf 138004279394346) (lf 57181383196708) (lf 57181383196708)) (node (lf 3195211) (lf 7305766419586253045782) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 94567060373548) (lf 909828290939273254) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 9150639022727563657306) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735147) (lf 1103509466550960216) (lf 8523735147) (lf 8523735147))) (node (node (lf 7527046280383705464964) (lf 1117002668079775816) (lf 8781541988576371720240) (lf 7527046280383705464964)) (node (lf 34638307581975) (lf 119855223881780) (lf 34638307581975) (lf 34638307581975)) (node (lf 696403) (lf 1130514566540247052) (lf 696403) (lf 696403)) (node (lf 66528373178456) (lf 909801897828368392) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 85771907383428) (lf 10470015004) (lf 936856480941473860) (lf 85771907383428)) (node (lf 1597507) (lf 126452293746742) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 1103489671851704356) (lf 6510338139) (lf 6510338139)) (node (lf 3162383) (lf 972858889278406676) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 123158187999296) (lf 1302683) (lf 1302683)) (node (lf 48933703852103) (lf 918844283602698312) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 1130534360165761072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3219847) (lf 8560226081394077073430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 105562444922932) (lf 909818390502785062) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1053936879261270060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1117019159881777254) (lf 130306155323589) (lf 130306155323589)) (node (lf 1076488969238724782) (lf 7305586267904576503816) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433739) (lf 123151745449995) (lf 104465953439806) (lf 1433739)) (node (lf 105016045559963) (lf 1026922976333217846) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376071239) (lf 1130507970007253012) (lf 6376071239) (lf 6376071239)) (node (lf 2056411) (lf 7453178237092054122508) (lf 2056411) (lf 2056411))) (node (node (lf 14564139157) (lf 11543167020) (lf 972891875030270032) (lf 14564139157)) (node (lf 15235375299) (lf 900822188511789114) (lf 15235375299) (lf 15235375299)) (node (lf 6510329944) (lf 138001058676774) (lf 6510329944) (lf 6510329944)) (node (lf 3293467) (lf 891794096388620308) (lf 3293467) (lf 3293467))) (node (node (lf 15101075613) (lf 125358016593996) (lf 15101075613) (lf 15101075613)) (node (lf 3837319128084159971396) (lf 9150620998433449492552) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 9076843046387410583718) (lf 1103490773108179006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 85771235786780) (lf 855785094605422618) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 9740205138888510980100) (lf 9328820278) (lf 1071961172301299754) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 105558753935412) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 1130507969201946632) (lf 7449747535) (lf 7449747535)) (node (lf 64877763379250) (lf 7305703361494888349704) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 9731940489) (lf 1026943867054456843) (lf 972888582535184458) (lf 9731940489)) (node (lf 69823350956087) (lf 981894675969933366) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 1130511268676403222) (lf 6510288969) (lf 6510288969)) (node (lf 9445858999802391134396) (lf 7453277316283856453644) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 120407194837147) (lf 688180) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713432342661) (lf 8633977051981774651456) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181459491) (lf 1130534359494672422) (lf 7181459491) (lf 7181459491)) (node (lf 3244337) (lf 7969741119849947774998) (lf 3244337) (lf 3244337))) (node (node (lf 29140078338083) (lf 14630764634) (lf 29140078338083) (lf 29140078338083)) (node (lf 128106595131529) (lf 1008918475173527628) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 138001863393348) (lf 136904835899593) (lf 136904835899593)) (node (lf 12885426187) (lf 7305658340891777351716) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 1335429) (lf 16644137080) (lf 7453367401470543560740) (lf 1335429)) (node (lf 1035923583015338118) (lf 1008900880973856812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 1117021358502264916) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764565946594) (lf 1103509465611436106) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 80999653353768227677749252) (lf 105562176651328) (lf 7674701315354766327856) (lf 80999653353768227677749252)) (node (lf 3959840803) (lf 1117004865827602484) (lf 3959840803) (lf 3959840803)) (node (lf 101553310987325458780586000) (lf 1130493675819008012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 7453367386077380771848) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 128651317035019) (lf 909831584642318398) (lf 12013756563)) (node (lf 4362584112) (lf 1035947767908483126) (lf 4362584112) (lf 4362584112)) (node (lf 120410684874907) (lf 1130517866014703642) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 972854491634925580) (lf 3318163) (lf 3318163))) (node (node (lf 14832345237) (lf 105565599039546) (lf 14832345237) (lf 14832345237)) (node (lf 127007083520195) (lf 9150593972437638709312) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132933) (lf 1103489672657010736) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342673) (lf 7305793441184017317910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 1008900883859898412) (lf 1044936279760633894) (lf 2483101701)) (node (lf 24741830492172) (lf 1116987273641623596) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 1026943868799320160) (lf 43985633099844) (lf 43985633099844)) (node (lf 69826438324327) (lf 138004682096734) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 981896878281670732) (lf 8781560002974881234992) (lf 253969)) (node (lf 531458844581576726) (lf 123153758814260) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 745555) (lf 137998105296908) (lf 745555) (lf 745555)) (node (lf 141303956300009) (lf 8560226073697495678984) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1237141) (lf 864776894657511452) (lf 8560262135479863541828) (lf 1237141)) (node (lf 6644359235) (lf 7379562422871689527354) (lf 6644359235) (lf 6644359235)) (node (lf 6510338079) (lf 1103496268921569316) (lf 6510338079) (lf 6510338079)) (node (lf 3293455) (lf 909828289731313684) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 1117002666804412488) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808136231) (lf 134703463465030) (lf 61029808136231) (lf 61029808136231)) (node (lf 10470088732) (lf 6493992588950267789338) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 13221798021) (lf 112155286732811) (lf 101166881308714) (lf 13221798021)) (node (lf 4228259887) (lf 5637586996) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 1130484879457419272) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047094321) (lf 7231817306008113594376) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695879) (lf 128652189450324) (lf 909834889216999492) (lf 1695879)) (node (lf 1126004373065261210) (lf 102263037575222) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973270551) (lf 1130517865612050452) (lf 5973270551) (lf 5973270551)) (node (lf 2056413) (lf 7305658327697637818380) (lf 2056413) (lf 2056413))) (node (node (lf 14564139145) (lf 119858310889516) (lf 1044953867785846872) (lf 14564139145)) (node (lf 55530505150531) (lf 8486484160886587736122) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305041) (lf 1103490771497566246) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 8781559987581718446100) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 13691240524) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1117002667207360584) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274597) (lf 1130517868430622782) (lf 7047274597) (lf 7047274597)) (node (lf 1035913685531148316) (lf 936849887898239002) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 13490004101) (lf 123151745204235) (lf 909835981346619434) (lf 13490004101)) (node (lf 4362477613) (lf 1035933474257109044) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 8560081958509419560968) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 1053965465221333003) (lf 1044949475108126800) (lf 1187977)) (node (lf 96111964126363120197550110) (lf 109959619084342) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769429) (lf 1130517865746268182) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 891813890684928012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6862900449933387776138) (lf 15435874356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 918844288368394372) (lf 8265060184905422045248) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369789603) (lf 16845832234) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 7453277321781414592534) (lf 3277119) (lf 3277119))) (node (node (lf 10773348923200854310916) (lf 136354475212896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107668906121) (lf 9150639015030982262860) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 1103492972668338246) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 13690830859) (lf 909817289648717860) (lf 13690830859) (lf 13690830859))))) (node (node (node (node (lf 1335431) (lf 94561490010123) (lf 972867685774458916) (lf 1335431)) (node (lf 58827831877675) (lf 981879282806997036) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 8486511200076538052698) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 134704133816400) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293082253) (lf 1008911876090232843) (lf 7305793455477668479024) (lf 95118293082253)) (node (lf 102266595197074) (lf 126450682986548) (lf 102266595197074) (lf 102266595197074)) (node (lf 114912724066449) (lf 1103478675124649996) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 8560172030501967134728) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004465171) (lf 10469408796) (lf 1044939574134685758) (lf 29139004465171)) (node (lf 12953575601) (lf 1026943867054456886) (lf 12953575601) (lf 12953575601)) (node (lf 9224362949183415074970) (lf 1130534358689366042) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 7453160227091591118868) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 126456320278586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035937878814244998) (lf 8634112159970596012096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041039229092) (lf 1130514568956166192) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3228009) (lf 7453376400973216923670) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630618117) (lf 1053936877918584843) (lf 7674728331454972461094) (lf 4630618117)) (node (lf 130304007577741) (lf 9150566939844758159404) (lf 130304007577741) (lf 130304007577741)) (node (lf 43985633050636) (lf 1053965466563592288) (lf 43985633050636) (lf 43985633050636)) (node (lf 110621361574202983892762670) (lf 7674476113383164837896) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647215) (lf 1053954470104891403) (lf 972874282844225584) (lf 647215)) (node (lf 1531963) (lf 1117021358502264884) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 1130485979774369812) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185273) (lf 7453151215494289850380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237129) (lf 7084387479601361141788) (lf 8781560015069509140550) (lf 1237129)) (node (lf 13356277955) (lf 8265006138411358617658) (lf 13356277955) (lf 13356277955)) (node (lf 8523604059) (lf 137999715909668) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 1071957876316946452) (lf 3162391) (lf 3162391))) (node (node (lf 15100797085) (lf 123158724870216) (lf 15100797085) (lf 15100797085)) (node (lf 44535120437257) (lf 9150566955237920948296) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777095) (lf 134704671424600) (lf 131407277777095) (lf 131407277777095)) (node (lf 85771235524636) (lf 828753601236353050) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 319495) (lf 123154631229492) (lf 108863999754282) (lf 319495)) (node (lf 7449468971) (lf 8456159284) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 1103473177297993736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 60480119504944) (lf 828753600028393480) (lf 60480119504944) (lf 60480119504944))) (node (node (lf 7600842271574581133446) (lf 1008926172627337306) (lf 1071964475802632260) (lf 7600842271574581133446)) (node (lf 12685107373) (lf 981890277923356726) (lf 12685107373) (lf 12685107373)) (node (lf 6375923735) (lf 1130488178931875862) (lf 6375923735) (lf 6375923735)) (node (lf 2105565) (lf 855760899175432204) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 128654404042796) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 1026922978078392378) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430691536) (lf 1103496269055787046) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3326247) (lf 828747003898052630) (lf 3326247) (lf 3326247))) (node (node (lf 3422904355) (lf 15435874388) (lf 3422904355) (lf 3422904355)) (node (lf 128107668906183) (lf 1053954470104957004) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 1130531062570352702) (lf 7047274569) (lf 7047274569)) (node (lf 11543085067) (lf 7453367395972985421850) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 106507) (lf 9329164342) (lf 111056983244842) (lf 106507)) (node (lf 106114751766673) (lf 918844280247222324) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448519) (lf 1130517864806744072) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 909828288926007304) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 1117015862219309152) (lf 1071975470918910040) (lf 1712273)) (node (lf 106115691405487) (lf 1026932871938015286) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930377) (lf 1103509462121775126) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826371108926) (lf 1071957875780075532) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 8043618172539877081226) (lf 12482723894) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026932878649892996) (lf 981890277923520576) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15772442819) (lf 138001997414442) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 855785094336987158) (lf 3195205) (lf 3195205))) (node (node (lf 125355869642914) (lf 136354743648356) (lf 125355869642914) (lf 125355869642914)) (node (lf 8560262138234951729288) (lf 1035947767908483156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61030076801099) (lf 1103500669249847366) (lf 61030076801099) (lf 61030076801099)) (node (lf 14630469643) (lf 7969786163542802956324) (lf 14630469643) (lf 14630469643)))))))
set_option maxRecDepth 524288 in
private def p32581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36497952fb8106088297cc269048d4bde36c86d504994bd63d28766a5e7031c14452f181fa0a22977c06908fe4bb619f839aa5d71da43ce872ca5d303cc11d8280a5cf0f6c1d051bd8d2e46f2972c08701e608ec93d52e3a40e341a38ac769001e1e7438a52e199fa1bdc68052df84ce085296ec3b323b703048ed806ea5b7192c68052d984ce472a96bc6970d614b561ed84a4a5a7490c3b252d18e6e0302967cd0d23be33b2965c6cd0da2268450592cb05e22642965c6cd0d9e27ac50592c98d4214fc37e51ad861e1b3436892cb259246223b0c761235a09ea93bc1dd24ee4782966c05f23c23412965c6cd25960bac1788ba2a5971b3459982ed15cd4b261778ad2a58f089c3b287ab0eb24b1692e92c38b4e1912960c6a1257f14d437e52bd9baa11d46f052bb835e48528efc1b523bd064604486cf0da2064295cc0890d9e1b440198035194e333c0c8c10f032205f295bc0f123b14ad6366827125671204325473d8e7a1ebc38e52b19a0a180c68a5179a2f2316a2a1c1630a86346a952d2a506194abe23b847325214ab60db830ca55703bc8f752a984e24a9e366864aa5374a6c13886d1061a09c436692a581b6192a31ec2910541170e2e1805f0e6a1d6c060863d04254a6e4b182070d9a4a6a951c223241303049048762a5331eb43b04c97a532325c64e522381ba0c3290dc6cf0d9a360c8d88d7e8e23017c12c80c10e661c443ac86cd24ba486c2d392212445084602f91e1042216dc6bf52a18f561d6294fc13319c54a7607480e518a94a6e317895ea53308c41168d26a52f1eac38f52958d9e1b3463d91b118ed4a4e02f9288a52335748d88d58a51f137c6b3528d81d20394919873918a94a2e36786cd011646c42138cab088e37f264bc22b192d4a2601a806ca50f35742db8df8a50b1ebc39452838d9e1b346818d150b6e46c468852818e5e1d840608163044d49fe3168c30a4fb03d493dc04f015549e6041805f03ba497493bc22324eb1d5c939c7af0ec549c602f925ca4df1cbc3d68726a3df021c02280aa8f131b443668b630c5e2d8239cc47d23dd1c6623a84791bf11c5e3c580c10e321ce2385c7550eba1c2c38b871b0f1248da936c71124d71ccc060526981821cbc399870b0e221c6c3c39237a46e01c2933c0c107261ccc932c7ab0f0d498e3aa925ca4c3017c0308d58a4bf479c6e1525d83ba08328f7c0870d9e1b348f7525b8d9e1b3423a847924b3367c8d88d9aa4af180c19a850b0825477e04491dea4ab020c11680e5000d494e8d88e02a4a311ec6c5524f9a2246c468a524d80da0004099524b8092464a924c08b248f11f406f5245a47e030291ed23d0181490e3d58740a4831b344da862f137148fe3a087ab0e6548f639a85c38b8604ca91dc65518fd1dc638b8770a473195468b5237800a0e4a003c2590d9e1b3413d91dd0eda001c02e80610e16338c67987612362088c3018cf4a46b02040418d04a46703b40748c7ea463013c0fe51d9810e06548ec473f8f5a1cfa917c06d245b03048edd1db0e3548ae136922980ce0852913c7a50e99489613691fca44718d450552218da2087c4d28637133d487e136921d8da206cc186521b84aa017c36891dd061e0c1290cc26d061947d68fa8754a42f068c099521583164802909c5eb040548463d68754a41f1b6436a824a8f071eb43c1520d88d601840d3920b81821cbc38587930a5e125a904c7af0e61481e0d992058da2480e134831f0611480636886cf02f702240bd51ff818e0a028fec6d1061947ee3a187a50eb547e6099806d23ef1cfc8fac7ad0e3547ce3d7873ca3e310b420651ef888e109a8f6c7170eb947ae3ae80c10e2e1cda8f4c6d10609477e36886cf23bd081e8f38dc883ff07fc00b8206a3cf1b448f2c31d0609478e04491dea3c3077410551df822605fa8eec27b01821db48edc7ad0e5d476602680aaa3af1b3c366847708e6475670491b11c35474e36880d301aa0c328e8d1cb1a89473e06380c906194736033826d2397078c10a51c984d2460a8e3c069067e0e7a8e2c019005a07f28e1c04b22e9470634f86faa37f1b443678307811205fa182c30701b20c128dec4fb0bca1aba0f5c1e903d61a3a8ddd1a1005d46e635186fc89571b4416b44a18942032c25551b789d646d625784c6a3670054015837683cb07948d5517d868e45f28d8c08b09060d1c21551afa35e3acc1d88ea48d971c0436551afa34e3adc1da8ea2a35b1eb43b642d98da20b7c16c51ab8da20b628d4c2e30ddd469e1e383af1d514696034839a8b871e943a145bb80d2120c1ce85bb0b861a3a8d1c0d101ae00ba8d0c1e503ce1a3a8cfc06909060e6a8cec52908c1466e38186caa3331aa43645197805604ba8cac52908c9464e03183f500f5464627f86caa31f1a44365518d8512462e06c81d4a3131b343688b64a30f018c07c807aa30b018c1f7807aa30703f48c0c327051145fe135864ca2fb022c2418422a2f715742ab86eea2f331ec2858c86a2e3022c1a09170a2ef11fc03483d1067e0e728bac06301f60fa403d517380c611fc1ee839ca2e3110423e8422a2df14b417386eea2db14b4377516b880e143a8b4c4070c15459e2038514a2cb1a5c2e785d50d61458e1378214a2c31a74359515f84ee19828aec52f22b712dc287423384ee08ca1e7c389079d) (ReplayFast.packedGroup 6 0x102c1134d27800e349a8d6c42b005a0852693c1b10edb339c26f8da8800f036c06c86cd0c96001a159c3b9043b016c9344007835e0bec91a81a100b61b3c366921f265e4cdc10e82fb243e4cbc8e8800708ea0aca003c2fb243e4cbc10e91d1035e48d40d0805b01821cbc3d6876d000e1bdc6c59331235a34fa003c1af05f648d490f932f0342016c06087350f4a1ddc10e82f90e5e1eb438d81b123a2001c9a38d26800f06bc91a81a12596087c00351d1835e0bec91a81a100b6364471b91d701821cbc3d6876d23a246b6115827a843b0bec90f932f035e48d40d0805b0d9e1b349a5821d1a3e4c4c0d88d011c6e04248eb80c10e621ebc3a4816b0a16386c8d884df1c11087602d81af05f6487c997934b246a068436786cd235a494430186010566030439987ab0f0e4b3410e8d1b1a2a06c48d88cdf09be3442966c2b30dee18dc06d80cd00b61b3c3668e15236210ac701832f06824b32159c6cf0d9a11ec9b1421d858a1b443678b5b035e48d40d0805b01821ccc39a87ab0f4a1e1c3bb82fd0362087425b82aa843b0bec10e8cf485570acc155866ea4a348d40d08d0524a206c40608ce31b161cc43d7874909c2137c90d44e18212142c2ff816b0586138426d866ea6c711e49295361a36238529a5d23503421b3c36693379a1a37846bc8ddb03624c7467680c102121cc43d787490f1e4cdc301850b08260ce4618816b06761bc4163866ea6870bec06c80d304291c6638c8e0908e2386a99dc72f01814cd639c8dd4a65f4d1412b8d78a64b48d4682932383ba1d12927c6cf0d9a11cc23b924ea63b1b3c366847308ee375498dd1b11ba14b6e96d826304ca354296dcd6f04c23782929d2531c294b369978deea43b137426c866ea3d71b3c6bc8d830dee142c6164d2d8b6e4972677c5b7265d2d263018b591862104c562c2c70e6f1bc439b42b18d9e1b3436886f7058a2d6c17e8b650a1614243008d5d05530ac4154866e8623180c5ac42fb83620bec1888ce28e8b47ac106431185f6036c06c86cd25b60bec6708cfd263a06bc66f80d90d9e1b341888cf50a16180c61886f7243a33b239bc339067619ba188c311035e337c04080db019a016c36786cd236210ac679832f068216dc6778039075a0e4c3c287af0e1a003c0838cbf029633aa188c1dd19c50bee5a483110e6e1d1415782fb1a5a1b446e18da9064e4d7c562474596920c4439b82af05f61d143688d8b058a25fa3a2c05b04c20abc074934d05f602040d781a10e8a4c4c37b847b2649495699180c085f709840d781a101b603643668d1b259a1d643d5877505f61bdc3258d1e9a5b1d141628d731aee0c9c59e8aeb02be14c449b81bf15c11d1636786d126762b2a39bc1af0e6e34345a4813101b24d8c18887451b6634b492a934d1bc14b9e06c864aa4ab06bc68686cf0d9a4b9c6ea850b171a47a63018d789a5b06bc68680810342031c066805b037a0c9c98d80e904aa4d346f0847b23ba08a46bc92550456329c93d8d2c8e6f036490e4311835e03649b08311243a3432188c0d926c24d8c1878b4901b61b348f493432696042404081a101b60364069805b0d9e1b341888dd701d611b4060872f0e621ccc3d687af0f561c6c38687490f1e1d6410685a70c9e37842db8dd123623754285816703021cdc1978005073a0e940384737818e033402d800f081a00c4019842d015a329a188d34b00b61cdc106875d0f3a4b9c6ea847306214b9e36786cd26691cde06d80d901a61b342d3864f1bc216b42db8ddf25ce3742188c0810342016c39b80c101d20c423a2d34b0342016c9b2820b0eba1e743a29306a6cb036c06c86cd2687098c9a15363a43a376a9b0cb49055e4d729afc2c51b154d76368899526b70bb44bf535983ba0b141148220a6af15641ec84a8a6771b4429f8ad6969306bc06c86cf0d9a340c90e8d511ace2d24993850b1aba46c426f8d58a64f1b3c368932705d60bbc5ad4b4981b2036c3668b4926752cf636786d115be2e3c1788b3c9693359c06c921d1aa206bc68186d10dee351c16281c116914d5619f8376a6a7016c9a353518c5e2cba9a7c2c505ed4d3606d80d9254d4d2e0ee8d78a693016c03a5347806e01b29a2c25d04a636529a1c64b1bc14d0606d80d90d9a11c423a8e031c6e4cfe2e3864ea67b180c70a533b8c9635ba0c8c033006a32640c88cc2a55f1b3c36692aea67309946c84d27a662349a99bc6cf0d9a375499ad1b12667137c6e8533181b2034c8e551d181b2034c8e8421d81b6036406980cd00b61b3c36691b1085633cc016832f0682087467785a7265f0eb41c9532d8b4e085a995c30f051147e602d924d0f3a1d741058009000647e2926c05b0e461d14926532988f6475a993c6cf0da22c741768acaa64b030417d93238e6a4c863d28776a63f08a4140531d8d9e1b34239847719ea46c4679531b9b2a0abc673531984760a2a956c6d104d24ab23a5c1090346020c16282af02ca4c1c921874a968b46b45a253178f3a1da2989d3131a3d4c5606e84a8a6270b146c847818f561e023c5c77b0f154c46135864a8ef31de43ce874ea4df49bc060530f8e620302986cd73058a3652985c05b01c6025c0379309a52e1caa983c10902654c161628220a60712dc2978510a60314bc61b52d980ce4b6297fc26906114bf63258daea5e7)) (q (ReplayFast.packedGroup 6 0x383408480eb08da030439787310e661eb43d787ab0f261d243b1878702ca192c706846d01d6034406b80cb090e37e41d98e1105f608820dec50b0d9e1b346c181bd01161214010842aa6af1b34959806502c61b340de825d25161b3432580810a16383407581a700b611b406087330f561e1c39887af0ec61d2439787ad0f261c6c03280d10196121c6fc83b31c22088417d8165265b00040374e1180b6075c00681dd07264cb46ae42fb83021b5c36a822905f602ac058805108b50bee706846d0dae1b543688461195e02545a88531092d06f628581bd2435058e0b182fb04e24d7c6ed42fb800e1b449af830d1bb5058e0af81630102016c70882fb09164d5c128826b04e24cd46bc931d1b2a038c019822d24de025a9c0c481254d4d0e01080de85f7384404086d70d9e1b54366934301161214213842b085a0d04232808d26ae0944138933505f64dba9abc6cd25164d0e708850b000e1b446ea925184e20c32708c50b0d9e1b341628e110036008406b9250a5171214325525784e2192a708c2c51c22496a906c5a70e893846162850b02be058c040800700b61b3c3668477037a122c07f84811b064624045842701c600cc06f842d0132094493741bd8a16001c36b86cf0daa1b346c1808b090a109c215842d068211940de8c911b093766128864a9923020417dc0eb076648320dec25104ae037c0798d72800f1b3406c80db035e001c07180eb037a324c68b87390c964d0a0dec00701d6038c06d80d90d9e1b3436881b3037a4a2c64892a705f637646ed8e151c6e0b141884dd985f6324400380e301d6036c0de928b03661b3c36686d11bb22d645ad8e110dee495a708cc910da21b3c6ec8b5b01b2036c00380eb254e06c46808e2909a614d4719855916a9376617d81b303620b146768e1109a63762708c1b301b6001c07581bd05f60b146eb93571ba10bee06c80db05f6001c07581bd254e32440d981b101a61b3c6bc8d7f19c6362c6c88d850dee134c6c383d917820e6c1d0833f0b8a35ec1e28d8e9923001c07180eb01b606f494581b119224e0470a938509a638429c2c1bd01b6001c07180eb25164e0470693571bf14e060de80d901b64a9c9bd925b03664dbc16286cd0da2180c0e08b44a6af031c9ab53398ab212a20dec1b30362001c07580e30d9e1b34368934d037a4cdc9a082c516b22d6c9a586030dee1c5499c8cfca69738dc26f8d00a6834dd46ed41bda69a06c40d9800701d6038c074918919224cd416293390e2a142c0de8da8a673137c69fccb70e72388238ace1b1c2a1bdc9a541bd800e038c075918903664cd416281b1192204249a680b9035e48d406c83350a1638dc65b86030e2a34fc97281bd25d14cd66ed8dd7194e142c99a4c91a6fa324439c8cf6a313362c64e8d850a161ce46c14737847648c238ac05b006e076c38a8226800f0bec0d780db01b21b3c36680070e6e34448d891d726851cde00381af05f648d40d080db01b2016c8c481b103664de49a080c10e621ebc3a487630f1e4dfc8eb86cd0d9e4dfc8d89381267a4ce4084816b058a0b1c6ed8dd50c06104c39b8c30a7071bc4337533d9a024cf46f053818d9e1b346bc921b19c6362c6c886f709c230c29bfccf31afe374499ec109058a05aa99ccced19ea474420951ad8dee4cf28c4c007035e0bec91a81a101b6036406980cd00b61b3c36681b103664dbc9bc925b2682030439887350f5e1e943b18777269a46b48d8937b26fa0b140ef8e150a121bdc8c4933905f9077e16286cd0da2180c2868b65044e1bcc0ef537d99fa142c67a537b9c6e142c8ea51ad8d9e1b34701850b235a37e29bcd37904ba097c6e891d71bc14de66bc8d7f23ae4bf29bbc3a507354dce97e9372a683036c06c86cf0d9a4a9c9948e0326824d828eac6cf0d9a47529b7c6cf0d9a37446ed91b10a16375292dd21b0a16362a003c1af246a068402d934d24b6001c68f8d0526de097c06052578c063752003d257000e06cc693cd2726eb137c67653739af2097c6f05257800e496c9a681af246a068402d81b91bb635e46f0825f01821cc43d7878f26e6495c6ea5373835e0bec91a925b0342016c003934d1bc235e412f80c101b6036406980cd0d9e1b349b8c42b24d20d046e652e1a46a1b3c368937116b605ac08492e0a6e30b1499b536fa4b64d3417d81af01b6036406980cd0d9e1b349a1842b24d20d04687536d885a109a9b5c42d092d4ce630082aa800f001c99c536989ba19ba966c3ad00e1001e9a692cd268606bc91a925b0342016c97e80c10e621ebc3b182c526d208841148006a6d30bec06c80d303ae0852003c00726cf031c06c8284a6cb016c06087330f561e1c1d6833107264d8e2d3821aa6971b3c3688b5b0a164d1e26f8cf4a68706bc99fd2cb2562347a209c60308254ce60d8933799c64cc626f8d8aa5fb097499c52cd81b6033436786cd085600b49a152698e661eac3c3832f005a016c1d6932d0725496e9a6847908ee38da928c42b1b05349e0d98dda83c34a5c3ca4007800e07840d98d9483c3001c06d80d90d9a078492d92fc83c30bec0038d7304ba06bc68382c5246a068406d80d900b61b3c36686d101821cc43d787631a4e366c8d88d9f23ae36bc3018b6516b2089c379850d03bf07840ef866ea3af1b3499f51d184ba0b14005800d02d6) (ReplayFast.packedGroup 6 0x30439987ab0f0e0aaa8f3d2071bad37869c3832f0a5e4dac2144d55845a11f4677d36d066d224610e81bd11220ac467780e901c603ac99a8269258d33be0b181bd043a22441588c9101161b3c36680dd08560d04197825123624ca40d3808100b6030439987ab0f0e33bc1348de11aaa16dc8f34cef82c6324402d936f1aa233bc6e64891837a4b3444880e901c603ac99a9207258d224610e8163259a1b3436781bd23624ca40d38081112237849948081034e324412f805b01821ccc3d587591a5a35448f3d1e71a9d37866488dd11ab21c446cd489182c64ca410e92cd192219ec36686cf037a46c434185d3000e1b446f493910a7e224404081a704be016c0608509058e37849c993429bc3001c3688d511bc20c229c9c7330f561e1c2db82aa9bd3022c36786cd1bd14e4600386d1061a375a9a1d2071ba14b3610e82b1858a0ac28c4c34101e61192158c53f056137a623e8101268610aa158c6d11349087600386d1043a0ac490c8d789bc30c6c6a74c91840e3782158c21d1af249b40b18d911a8e098c92d81bd01161b3c36680dd084e10ac2168341192237a210ec1bd0116058c99481a70102016c36c86cf0daa1b3410e80dd04a2109c215842d005a006419783410562099c92d8d7b1ae6324401c83ad01d24624060808d0e5e092c3d687270efa026c1b18c970b060802963cca10e72368a934c05b1c1237d4708c03925990ac60de808b0d9e1b3410e80dd084e10b4128816324b6364464882b101c6462210ec1bd0116058c99481a70102016c36786cd258e3844033925b25fa030410e917108fa35ec934842a843b4bf404585090d9e1b346c2932b01960872995cd85265202040d3805b25fa030439a87a50eee364437b939126d20be697e932b05f14e466c293290102069c02d92fd01821ccc3d5878705860aac2d39356a6d319546b9535780ce086a963c0e301d64622708c16305623642448cb650c5a2d8a19bc03301350ac637b8163265202040d382e925b6016c06087330f561e1c39787ad0e4e19ec36686cf037a46c434185d301161424368925b1a8e16dc5b1815f05860aac6c2918908fa00cc9b6809885574e1c19b9368837b142c0b19329034e020470d81bd1b060aac6ea826d04d2225415842ab8a16360c0de825102c6386c2849329034e020402d86cd0da20b1437b8b650c0222441338d9f01d2030439a87a50eee0bf46dd82ab02824df2448c1630a16386c37b8d83058a357444886d115ad2246157854126f906f60de81630a16386c00386d1258e22449ab489581d23842448cd830da20b1437b889511224e2e07f80dea58f058c2858d83037a001c36893570e2b11fc6fc82c50e2a15060a08dba8553032c14441bd82c6142c70d9329034e020402d8e0d01d60aa412880c10e6a1e943bb8d83037a37541368269056335743888d9e837b142c7068e1b037a099c2a041bd8a1606f470d42a98a16383407581631c36142499481a70102001c02d86d10562360c12f80c10e621cd43d787a50ec61ddc154806726ae383470d86d1058a1bdc44a80df01fa150632a8d9e8553001c36893571aba077412f81a701020b1437b822705fa180415442b18a16383407581631c364ca40d38081000e016c36880cb09120e046c1825f01821cd43d2877705620c349b742b18a16386c12f8e0d034e0b1437b82f9061e19541448d9e837b069c12f82b082c7020402d86cf0d9a058c0de8541011646c4242842b1c06362c1a08def00720eb49638e210e7232dc071938b04a209ac1378da91ace08b40ee822100e24e3e94b8764a717121495352c78102016c075846b254e09441388ddb034a476a2a0c1bd02c6020402d86cd1c2a1504240938b04a209ac13782711b52359c6ed8d8b01d207740d2938f08124b1a9c7c481271b016c366935ea7174e042a0538981d211c41594541837a3854040805b0d9a388407584690a820374128826f04e2359c6ed8d8b03ba06949af45418d9a1504325538588d2016c19a9384a70f016c9c2c3b3072515060de8e151c4215049368ddaa6470c6c6e1526d800e47f22a0c1bd090e380c1d9833508d203ac040805b0d9a06946c5825d01821ccc3d5878707260bee2d38646837b020436786cd034e142c17d80cf01ba0944135826f04e206f42a08d7926de37546ca8427088210ac074832f258635522a0c1bd09160bec137826b04a20374067850b034e058c04086cf0d9a4c8c8d884270e721104215832f1bd2328402d86cd0c8a169c6aa8d590a82366a6aac05b08ee49b46aa4ca181d2038c6504d5580b61e1c3ac8393075a49746aa4de98a16069c040805b2312486c6bd80e3006611dc6f4532384de09ac12880dd00b6360c6cf8d5d01d215060ee86cd0c8a169c10687450eb215043d587650eea088413b82f8837b0bec138825101ba033c28586cf0d9a06f49b78dd51bae0876213842d192106f617d826f04d6094406e80cf0a16069c04086cf0d9a06f49c291b1084e10ac2168341258608726f4c3ad23b508760d380812646368c6fe8de901d211dc1d6821ca647069c040805b01d611b464893231ab14e1602d86cd1c1a3574075846d03ba4d7e961874485f71b3432582fb0a16001c368848526af0c346ea4e11a40e367a17dc6cd25661b3494581bd04ba4d5c28581a702c6020402d86cd26fa))) (q (q (ReplayFast.packedGroup 6 0x58c36786cd0da238dc7148d9108fa1c5416292cd96b22d6c0b586050dea49fe086810b0cdd387606e81a50672020402d84850902121c7068e211ac237f419a826101821ccc3d5878724fe137c1c98cf7076e050c70e527f8d9a0bea929c7af0f1d32ae0458426969716d4206433982c6020402d86cf0d9a2d2c19c8e331956376c6e881a700d246c46ea8cef25b63244060872f0e621eb43d7871b0f1e4c4419793770b6938ce36786cd08da11a49294cab86722d2c0b18cef25b61d1436686cf236202040d2805b01821cc43d7878f02c61b4465583c9259a4da41628b5b24fe069404081630e621ebc3a4933d028638ca9b4c7350f4a1e6c39887af0f1e06940b1808126d23642966c3a500d20cbc1cd4cab8e621ebc3a4872f0f5a1c6c0d281630102016c9668cab26b30b14996d32d02d549fe209936a99571b3c39a87a50f361cc43d7878f034a058c0408d911b161bdc2a38bc10a96486c6c3840d07a610bc6bd47458d9e1a0c33d86cd1c0638242e986f724fe30b219dc05b01821cbc3d6871b00e2000c3a243399696058c040805b0d9e1b342338cab1bb637440d391b1090e375496d8c9101821cc43d787490f1e4c440058339067605ac6bc82c70c064e0c6185311882635e2655c4671696058c040805b0d9e1b3436881a519564b6c06087310e6a1ebc3d2878f0f3637948d8935926c64c449b482c508262d6c9b5c6f71c294da66c586f70a8e123c206921aa6232d2c02d81631956119c04081a525b603046f287310f5e1d2439a87a50f361b3436791b126224d641d287330f561d6406b832f001a0e7c2d3820ca6c71cc43d787630e92069404091d51b2247449b15311834a119c04086cf0d9a359c6ae8d6f0dee30c42a3854b09c24c429acc6cd0d9e46c439887af0f1e058c966936326b21bdc6188bc1073218b4616535988ce058c0409358a6c71cc43d7878f0e92069423380cb01a2058c04091d51b221034162842d085e10c40b48df5197a060402880aca6b338542098d8aa59b1cbc3d6871b0b6937960b186cf1c063824661c6f713dd32ae0d28467010212142438df91ab2098406087310f5e1d243b1878f195610348e88d7e9957098406580d1010210b421784311bca32ac0288d7f26b202ba2dac05b0b692d2e0b186cf0d0619ec3668381198633bc2e98b4b1c7735449918c909697330c67792db08d6058c040815b000e016c36786cd034a030439887af0e922d2c045842b004200ac09a92e096971ccc3d587870e621ebc3c7867b07021a0c2e9846b02c60204966938716964a1c2db84131a8d2d2e39987ab0f0e11ac0b1867b07021a0c2e992cd270e1cc43d7878f0766020436786d11c6e386c6b78d91099e10342d782c51c6610bc71d8b4b07d637d2966c6cf066a0e3c70a8e1b0dee30b2661c38102c61b3c341867b0d9a330c6ed8d51034e4b349a1cc91266b174c991c5b7185a18bc61552cd81ba11ac040805b0d9a12146ea92cd05f64e12966c7870f561ccc060825b1af1330e1d9846b0102016c0d292cd25b6030439787330f5a1eac38d8787264604dc0378005006a4e1c66e85b719854c8e04081a500b6030439887af0e92058c0ad92e0a59b0694235808100b64b3406082611ace137c267931199c2050c6b252cd890a037423586cd0e621ccc3d787ab0e921e1c96382fb270d4b1e0d281630102002c19a816b058a360a92fd2a9192137663668dd8a46f03cc6f0520d8d9e1b348f3c08b0855474e8e980dea3af19546cd4def84b2098c6a54de180ce099c06f4d55877e125a69fc26f23ad33be366931091231b344484cb784ce4a9a5b2c05b2419268606580dd05092246137864a8a874da46c241df855e47e20dec25704c2352a0b1c163037a077c2a1830924be376a184c8910102069416283089123038c0758d3e861338dc12f86cd0d9e46c470184790116016c060872f0f5a1c9c1848da90caa388439c847d0b6232da184c6cd0d9e46c41848e371c0611e412f805b01821cbc3d6871b0e661eac3c3889100ce1cd43d287770e621ebc3b1800704ce37a471089a116c34d8c9c349a184ce097c04586cf0d9a0cbc006842b044e032c31782f8912338dc701847900b6359c2db92368b6b00140374543837a362a184c6cd0d9e46c470183ad076637bc8b88e2083bf058c0de8e37010238540ef80e91b52481c6ed8d8b0c060b1418482672306370a184c6cd0da22d946c580b91c6e359c0ee82270eca1eac3ac86350172016c92e42b19ace38dc341867b0d9a1b4470185d30b6e2d820efc163037a38dc70a847503be376c6c586030562487c6b342b182c606f471b8d8b0102056c36686d1056236a450587110a862682158c0070da209a4991830883bf058c0de8e3708ea020402d81a504ca030439887af0ec6077c6c542ab8bfe19ba10ec6a70cdd06f610e8891056206f407180eb243e4cd20dec21d02c606f444882b11922097c0459329034e020402d86cf0d9a030439787ad0e4e0aac90f8d950caa375c6aa93348b6308b467742ab82c64ca404081a7043a06f444882b11922097c02d80c10e661eac3c3872f0f5a1e4c00382671bd20aac8f386cd0d9e46c4368853f16ca4d0c31685098766022c36786cd1bc10aae00382671bd202040d3825f0a120b1c8f386cd0d9e46c49a182ab0b6a16c433742ab80b6) (ReplayFast.packedGroup 6 0x1ebc38d87490c722b141628ced8caa3242562c1630102016c99646f58d9e1b34368930d19da36ba31ccd730caa36422a1c0dd000e1b446b580dd000e1b44186848501ba042c040805b0d9a1bd424280dd0216020402d86cd1af235cc12b86388673042c19c8543034a324432a8ac51b29150e06e80070da20c3408583391bde150c1d991e91c66359a8f4c10b1bde058c7198d511bea35ba719c08100b6030439887af0e921cbc3d6871b02c6056c19d80710b6e0004648931302d537be96d8def040d150e085848b0672150c6c8433981ba001c36883391ad70c348c0433981ba001c368830d06712b1600380dd23f91c66162899a86730ecc19c848501ba042c040805b0d9a1bd69a286399ad6030219cc0dd021602043668d731af2351c12b82fb0675042e0b180070d9e1b3419c806704ce042c23384e10dea4a9c99487191922388408080df11da18e44714719a652481237ac4e108ce099c1c084771c4237a4677871889c311ac719410b958a0ce413380070da20c3408584e10672099c0338163000e3824953927f240a1bd48f4527f9bae32440808de924fe037a37ac6cf0da21bd28f4c6cf1b2235e46c286f7020223b406f4e09821a137438a8e09235b37d41884e099bae11fc6e84df58d9e1b4416286f716b51c560868e2908fe382226ecd8508fe35fa086c481090e37f2085c33904ce001c368830d09c20ce413381630102001c02d810b254e4dcc06087310f5e1e3c08693110672099c270810b254e019c0b180070d9e1b4426e86f5858a2d6c44586f701be0404714410b89c2020402d810b0c0a4dcc0608ddb0e621ebc3c784e1061218162408e208217138419c826702c60204003805b235a4dcc06087310f5e1e3c085810d9af2375c6488de91b0e3752085c08100b6030439887af0e92138419c826700ce058c36786cd0da213741628b5916b64d940b586f70dea37d4086810b1c5245c438a86050cdd1376270833904ce058c00386cf0d9a1b446c88d850dee37a45ad8c3109ba13646c182c3055546b604086cf0d9a1b4424284811c1a375c8f48d84996f0b148d644e189c22b16903918089c3138419c800704ce47f2270c4e1067232dc5628891240a376a93fcde51ba948160b183118d9e1b343688e031b1638dc8d882c506223852562c08100b6138419c8267196e4de406087310f5e1e3c0b186cf0d9a1b44902927f1af232446e891b1158a375265bc4e10102016c95e8cb726e603046ed93118e621ebc3c7830982c6020471b8d8b0612361c70a52bd89c20ce4133806702c6020402d86cf0d9a48149b980c10e621ebc3c7927f1af232446c38dd501164dc293fc4e10672099c033816302b6001c36786d101fa037c44588ed0dee4c4a902c4e1196f32dc19c4e1d886222da270c33904ce001c368830d09c1361e19a841296c31b3c3688b5b0a6a2d52270d18116c238749b981630102016c36786cd0da2030439887af0f1e13846bc8dd1192246c46ea8ddb158b180c9888b59158a30c2270ce1d26e6020402d80c10e6a1e943cd87310f5e1d245b081630d9e1b34368936309c2362c1628ced96b218bc5ad44e181021b3c36686d10dee2d6c6188547058a152c90d84e11b0e050c6714b618672001c5b081a5034648146764b619c3a4dcc93f8ddb067238749b9808100b6030439987ab0f0e1cc43d7874924fe099c03381631b160b140b5800b16c149fe70e8339000e49fc9029374a4ff020402d80c10e621ebc3a4872f0f5a1c6c1d980cb02c64d64245833904ce1364995520580ce4b7c01481349c3b058c040805b0d9e1b343688485090e460470e8dd11afe380c6fc91e9858a09748d6cb5916b6030430286f50e621ebc3a4927f02d546060d281a71bb53876040805b1c3a03048c091ad04ba36ca8d6d1811aed38762428e1ca303032c19c82672301387619c82670d9a35ae17d87330f561e1c39887af0e924e149c392c71ba92d2612d91e086730ce42dac00724090ce60b186cf0d9a16d419c846719de4af46b5931a867316d46ed85b502c6020402d86cf0d9a1b440d3833919de4b6c64880c10e621ebc3c78d6b1ba246c46ea8b491af1379636786cd23d2238a6b5cc911aa21d1636786830cf61b341c0933486730ce42da8dd71aa2058c36786830cf61b3423f8481268637422dac1630b6a1b3c3668d6b265238dc23c847526c21d126b5c46719dd16d60b186cf0da235ac67785b51ace35bc37b8b5b058a351a2dac1a50102016c19c8d6b19de4b6c06087350f4a1e6c39887af0f1e1cbc3d6871b02c61b3c36686d11bca0e048d88e1d0b6a0b145ac91ad16b516d61c08d8b243606940b186f70a8e152407e8d850b6a0e9425445b58a92058c04085b5081a10b42534e1d834a020402d80c10e621ebc3c787630e92058c36786d11c5236448ea8101058a07748e8840d111605a4110842d012a060411480b1197937960b186cf0d0619ec36685d30e8a4c8c39887af0e9206940b180810d9e1b4471b8d91058a2d6c0b58b570dea043408585b30cdd35ae19c81630d9e1b4470e92db1ad6379423f8e211c521bdc5ad82c51b0935ae0b186cf0d0619ec1c085d3267a359c6b08d6f1acb1bdc61684cf071216ac6b28bc107e235aa99ec1630d9e1b4499e85b716ae30b416286f71b154cf60d2808100b6030439887af0e92)) (q (ReplayFast.packedGroup 6 0x1b4436781631ae61c646ca410b801603ac0b186cf0da2375c38c8d848017058c085810d0216002c23392a88217002c085931d1bb5042e08582c50da2058c0b4c6cf133504f69938b3c8217002c085921b08e6362a085c4771b15002e0b1800b0216043610386cf0d9a27bc31789ea8217002c058c27124d9002e09e83390216058c040805b0d9e1b348c0932f01821cc43d787490ec61e3c108810d061205a46eb8c911ba246c46ea8de50c06104c208800b001a10b40b38223030208a41168ca701ea02c20b4d32f2302020436786d1058a222c0b58169056600240838181044208a4116822b235a0cea184c10d04220ce48c0808100b604f4085932f01821cc43d7878f0e5e1eb439381630d9e1b341848dd71922361c6ea808b0e7211f42d88ca68613043410883392302020402d813d02164cbc06087310f5e1e3c3b1874902c61b3c36882c5111605ac0b48009020e06041108229045a08ac159833b1bea0c2219dccdd197a351402984e085671b443678b5b0d9a2d643178e28821b084419c813d021a058c6c88d851aee0acc7048d7f0676194c6c7433b80ce0f6c2e283a0856735e410891810102016c09e810b265e030439887af0e92058c0ad814125c1084619c91810102016c09e810b021a4cbc06087310f5e1d8c3a486cd04de084419d8dd70902193c69f85a70b8237441598dde867709bc19c816301021b3c36882c5111605ac0b48009020e06041108229045a08ac9c08cd7196634e44488053019602aa108c26f0d9a3614240864f1a7e169c2e08d7f0566363a086c3392302058c040805b0d9e1b3408692db01821cbc39887330f5a1ebc3d5871b0e921e3c3ac821106762d2c6eb8dd11aa232448d88dd524ba104c2d3833322ee37325a5d1810102058c162816b000218e602d806c867735e419c8d850422043419c810b02c6001c36782731b2235fc704806906221bdc476938a84230ce48c0808100b6043496d80c10e661eac3ac87310f5e1d8c3a4872f0f5a1c6c09e816307020cec1088639058a35446968c908c7319ec34185d302c6020436786cd0da22d645ad888b02d605a45ab8009020e060431b822119ba49a4114822d00aa32f4270c0f50155084633d810d0d060e042e981630d9e1b3471d81630672043419d867b0d060e042e986cf042235bc6b28d668423058c086867b0d060e042e991810102016c96d80c10e661eac3ac83810d9e1b446c882110b6e2d5c1788c2c867719ec34183810ba61b3c3668d61264638a2086c3392302042c04086cd1696043419d934509c2326431c8d509933020402d80c10e621ebc3b187490672043409e81630d9e1b44162888b02d605a40048181044208a4116822b271a3262270c33923020204085833b268a2d2c08686cd0c72358219dcd7909c20ce48c08b4b021a04f412b921b1a8e0cec1d2808100b6030439887af0f1e0ce408681630d9a192c32280c916ca129400691f096972d2c65b810b268a04f40b1808100b61b3c36880c10e621ebc3a4876319923544162888b02d605a40048181044208a4116822b1933326493e8d2299931ccc3d587590902016c36692c4996f0ce40b186cf0da21c646eb4b4b82c6020402d86cf0d9a13842408dd91af20694060833b0e620e941d687af1af61d243c79171258e192c6c180c9081a1bd621684a489c30ce46c2413d8216058c36786cd027a13846d786f50a8e1d163cd8d728deb487c6a587451b5d138609e82e90672042c6d1862b0902497a09ec10b027a058c37a413d82160ce46d184811122042c6ca81a502c6020402d86cf0d9a1b440de80c10e621ebc3a4813d0a8e35cc98692cd1b5104f60858d95034a058c0408d73261a35ac0b583b7020e04246d38cc9027a339a19cc4e106712b1616282af1595151e36786cd24b10ce665b8547040e195419c810b196e151c10391d71ae61b3436791b11b3e058c3cdc60313d5151e2a38655196e4dcc040805b02c60ce42a38ced034a030439887af0f1e1d8c3a4872f0f5a1c6c0ad91d51b224c4c8e88ac5092210322a3c10b196e0ce436786cd1b2a366c6d791b11b3e36a40d2808100b6099406087350f4a1e6c39887af0f1e1cbc3d6871b02c61bdc2a3849509262d2a65bc0070da2494419c810b02c6020402d86cf0d9a1b446f78e3311224cbc2428487230237e47018dd1196e35fa719d181067237bc71980810d9a47a46a882550c7235e28f4c08100b60ce46f7825701821cc43d7878f0e921cbc3d6871b1c66058c36786cd0c8a47a41628ac502d6002c004849116ca103494851e9867238cc36686451afe0cec2df83cb1b1d38ce040805b0d9a037424391811ab2374413080c10e661eac3ac82fb1ab2016c92e8d7e9bdf042c04086cd1b2a366c0d284871a7e35cc6a581bd0c7307742a1cb650c890ce608581630d9e1a0c33d86cd07020ce42a1921f040e174c32a93231a95150e8c0833902c6042c31c433986721b3492b8339112246041d9810b0102016c2a1934501821cbc3d6871b00e935ae040805b02164d1406087310f5e1d2439787ad0e36058c986932c8a87042c2a18d6b037a09546a84d6b86720ecc19dc0810d9a351c961833a8a87042c6b943398216058c19c8543243e1bd46b581a519d935ae0b1810b0672150c90f86398dea4dcc1d9808100b6030439787310f5a) (q (ReplayFast.packedGroup 6 0x16c2d38b6524ba11cc3ae8cfd0f3a0abc926454383be338a17cc1bd00163454681800b1a0a07740428d0701d21b340b48d1b249e150a0b1c10b1122058c8ef84270422104c0de82f90c0b3574284c1df19e9109e00581688827001c90a8ca085f30cd42388085037a477c02d80c10e5e1cc439987ad0f5e1eac38d870d0eb2088417c928f19c10be636786d10112001c0bf810f0206477c02d81dd001e00d465f82af23c1088636786d10112001c0bf810f198e4a4c6a341638216002c68a88910422002c683800b1a0634140ee8471010a095c074805b0d9a05a49af410b8422002c003805b0d9e1b4406880d701ba119c2408487082605a4110817f0052043c132810b1bf2334c04280c10e5e1eb438d9293042a3562085c2110da2037406886cf000e08840bf802904ca043c00581690902035c0b182170b4e17040854265a68a4cbc6b9410b821638946c28e0d1b46020c9c441638da203443678007042208840bf810f0206477c00581690902104c233805b037a181404180c10e5e1eb438d826502c635749498cd484cb104c6b0929319ad058e2338211037a002c0b48481082603740b14221801605a42408413090e119c06e8d071a2a345c688825702c5084600592cb000e016c36786cd0da208841088d0d259e3244044817f257200ac132808304be180c6ea91b108563744233847d0826375c6ed83b30356476a132cd790423088400386d70d9e1b5436682110a12099c13282f90c02122c0458427085646246f045098422002c00386cf0d9a1b442848715011646c42158d11005605fa38ac50904424b6c30086cf0da20224003817f0206477c00592cb00b605a426e85c32436357467a81dd055e04cc3a187a50eb618b410945c38d9e1b44044800702fe040c8ef92cb00b6021423a86031a8e338c15781330e861e9439a80c101c6485464e44dd801605a436786d10112001c0bf810323be016c6c88e370e32020c99487430f4a1cd426e80c08a1319ec11086830702174c96d82110016001c02d86cf0d9a05a42848405011610ac015832f068246fc6878d1f1a364a0c1d684790dee0e4c48787870f561ccc06080e308261ce4649450984424b2c30091df0582142430185b1a68e3852284d1df2695137607185c284cb1b3c36885b08423099410880dd01ae088428482f980164b2c0038d171a3e37a49584211801609940b480dd01a2088496580070d9e1b3436892db04221c543a291df02fe040c26e860305f246c46f48dfc85f30be4209847f1bf11d1668b847f1a21084613280dd0016001c3a28de91a2e08447104745801605a411092db01a24b2c00386cf0da218048ef817f02060be407182c10b86180c90a8cae858319ec34183810ba6362c19d82c08c03002c99f426581ae034411080070d9e1b441328745067218023a2c00b04ca05a411092db01d6119c068800700b61b3c36686d10c02477c0bf810305f210148d8921b1ab233cc04182af24790be623392cb00b6181404180c10e661eac3a087190c06357417c8cf48e33016c68082f91add1816233805b1b06351c6718085055e030491f929e8c03002c96586cf0d9a344468f91b12561042e1d980eb08ce016c0858d8319aa020c01a91da84cb0884132809d01ae142636786d101a2001c19c44e18352340467a84898c06338a17cc2af026502768ef867b07021a0c2e986d10d9a0344367800702fe4bf4081802b240206041d980eb0916119c00592cb00b605a42448429085a138417c93370106030439787ad0e4e1e4c24b854916c2087c04e85090c5a170e90a8cbc8a131b3c29a8c2c89c3002c0b483810cf61a0c2e992fd00b638dc6c58d6719fa020c2db81dd055e170c59742f9a5fa0ecc075805b05f20cec041920a867736442db8d4685f30e0433d86830ba64bf4075805b0582020c19d42c19b22351c67186f7055e2cba132c0eb08ce032c06e800b2596016c68f8265246a341430081691a36030437b87350f4a1ddc17c82c124390cee060872f0e661eb43d587930f0e1422110c00b000e1b3c368826b09c21b3413582210c950c2636b86cf0daa0224043808b1926118470e8d1484430acc005833b0612088219dc00b02d2121c23380d701a20acc209800700b61b3c3688d7f1a22020c12e91df02fe030467981030e661eac3a0813306760abc6ac4309801612141848605001605a423380d701a20acc209826b000e1b3c368871923be05fc01482170b4e042c12e93368e33002c0b484670566104c1358d0504ba058a302c00b090a0c24005816908ce181412e871784c2351a302c2b3082609ac0b144e19a1a02240bf801d09c2002c96784872666376a2d8c08902fe0074270c0fd01bd104e005800701c603ac65992151a2d0cee00580070d9e1b44688833982fe00a496f43099a2a38548ef934685f71e0c38d42b3890233ba110cd170c0a08468ef84df19ed05a60d481ad19fa477c68d41638d9a0bec085c05b010a1c5c9c2400b800e1b3c36681630016038407480eb021605a46508da3010e1ce444a82110e8a081a108c2710902474a0b4d207021504363688168821708440b1800b01c603ac085810d0d9e1b341108ca719221ce43cd8dd484431b4436781630e3208466bc810b1b22058c3678cc31b1504366eb8e291b0a37d4710410b82161204677800b01d2) (ReplayFast.packedGroup 6 0x134c68c410b82160cee00382b082170e6c0858d5d067633d41578d831c361b3436882c515ae18bc56943118c062d12110c05f0e95042e19d839b02160e0411082c50622104a110cd911a8e338c157822088271b3c36686d115a62b2c301937a87374d3405e42118d9e1b343688ad31596101c564410b817a042c6e881b11a4d042e33d80bd01b633bc34185d30d9a042c6ae8e1b250e06c467a82af26a22cb2085c33b017a036c677821102150cee0d880bc8217042c6c54309820211fc06f42c3895e19ba0b1c16319e90646014801f0269043e937809a817b001c05e810f267e064415886d1058a0b0c6ae8cf51c360abc9b58ad685870b1436786cd0da20b0c1848b5905f2180c1578d6e86130c24161431186120c4409e8df5064e3722184c50b26fa0abc6b342c3858a1b3c36686d115962b4c28586031c6d0ac663781511b650aae49a82ef127d084616282b10a16084471b4191821e4cfc05e8d791b06351c6718d91055e06441c082218d9e362c92d86f7163906466c886cf0d0619ec36686d11afe174c19d8ad1162e2cbc59682c30a1a1bcc155410f817a001c36b86d504d60acc08792cb1a1a345462d8d0319be345c03180f9055e088424380df010e0644184422199be1384688410f817a043c1cd80690702121c159826b0dae1b3c36a822101f2037c0438461082637549b78dd71c3a329a209c6cf0d9a1b44162886b1116223c442937d080e0abc6ae439b84420e6c9a08dd087370b14158937d0736058e0b18df8856304f40e982b087374df42858e0309ae054c71642b18d9e1b445658b611ace0abc67e4221800e1b3c3688c6118b231bc8bc8ac4821f0acc13580070dae1b3c36a86cd18c635e46c18d4719c6018c07c82af021e121c06f808710fa21cc0c8c461080e21b2087cce3266235fa05ec0bd021e4cfc09f81908423180c1584191800e1b3c36686d118de31ec64782c50c0645e45ac410f800e043c09f8c5a821f001c2a0810f027e321a087c0bd027e142c15980070dae1b3c36986d118de0b145ad853516aa050c2af410b9b221a0c33d8d7f0ba60cec8f540bd800e04fc63140bb8176097412d8d5081771c5c6bc40b19b7602762858dc2801709ac14440078da2001c04e9219013a001c36786cd0da202c4045800b02fe00ac911842a8017002c682810b0016340c36686cf016246c46888405042202f405b80bb013a4b2c02d86830cf6043c10385d3250648844ae925d241e1c2c39c83b31a2d043e04e86cd04e24a2a058c6cf0da2043c044800702fe0054014810b013a4b2c0588191242a483c94d81fd192d02c6058809c842302741108211000e4892110c41301390846110808b000e1b3c36686d1073605fc015842b01ba08421cdc22102161b3436791b1013a002c02d8d031a22341c12a839b040e11e42db93248443027400386d124320274110841389124ab4209448981d2027400592e28443027400386d10442094418642218442027496584890c62081a244c22108ce4aa404e42218442020c0428d8284434b2c085809d021e08441388191040e016c060872f0f5a1c6c11086030e223572108c6d1000e0c3404e410f813a001c36892510c01042e2da809d8016001c36786cd0da2084404e8d0d1b2a02248ef817f0056042c6ea91b108563744242847d09123242085c00b013a343436786d10112001c0bf801d00524b2c0858d511af2180c8b18c908217002c04e92cf021606ac6ed410b842202746ca800b1a1a1b3c3688089000e05fc0878ccf08264a4c38d87ad0e5e0954042805b018211cc6ed409d8422002c085809d04ca109c0b486cd0d9e46c404584050016001c36884dd23aa151c688817f005610ac23e86551bf9137636686cf0116001c36884dd0a1205fc209802b021e10ac233847d0eda150c244c6550911150e02d8d9119ba38a4041803525b914260058cdf09c3137c68d44dd8016016c8ef8d07246a347c074847901821cbc3d6871b09ba48341a08e111a1d13760058d1f1a0e11f491c4427890a224204ec00b02d208440de86cd0d9e042c8d88405001602742a38d111ab203a48ef8718813b084408581bd07361b34367808b000e1b4421391df02fe00ac215809d08fa122667b84df1c41109e0de839b080a002c02d8d1f1a0e340c941847901d24c921cdc6cd0d9e46c4005800700b61214906802b068246fc6878d071a22340c6828039075a03a4038871b0f5a1d54962410ba596042c30091df09c2042c24486010d9e1b44044800702fe043c01580290422104c97e842700b613746fc8cd51b0600d4041839b01824ca470a439b80ce016c39787ad0e360e6a26ec10b0912180436786d10112001c0bf810f005600a4108841325fa109c02d80850a1213740604509a596019c02d872f0f5a1c6c28486031afe331c01a839b80de0e9410a80dd0735142639787ad0e36016c9448cdc8913002c0b4821102164b6c300841323be181408592db0912180226ec47308ea38da244c5c309b9109e085860123be4b2c2d882f92662180c9a542f9891234020c8cd9f1ae6180c6d7416389be3852085c10b1122109c108810b05f2104c0de805b02c6351c0c88d6701064abc91741638422042c0b182f90112477c00384130d9e1b440bf801d005606f42a1871907461c54284471983be33ca38ac1dd0106))))) (q (q (q (ReplayFast.packedGroup 6 0x443c034806d80be01b41d1871b0b4e1eb4931406d80da01d401c83a525da442217cc109034603a40ee808104aa0be411187650f561c7c949835382963d0217cc0f101d20204043822904564adc8098f41009e4a4c055871b03021eb43a38166844b02042a1407182fe01c481390231cca3f047b68083058a069408482f902d605940c0808304ae03c42468083010e089c11281db045249ec7f8433b8ec61ebc398838285f30b1404182570e9a1e943b38227044a075c0ed822924623fc2060c53f0a7a495417e407182fe017c13082f9055e3d847bb8e511ee202040d282c503ba089c3b287630f561ebc38f87590e6208342d38fab01d20304233839b08ee3e9c7cf80f522ee3e6401c8071074a0f0c99c8fa885f3098417c8e591f9a3d8409ec0e902790be6130805f0102151c0d2826120b63dc42048e6882ff0d4c0bf833b05f2409c8118e651f823b6412b8083058a06941168225091b1d8c3d78731209e03a402d825707050be615782f91ec10cee1a9833b06a605fc04081a5091a409c8118ed904ae0b1411682250ec61ebc3b982fd0a7e413a246c1a50102017c130848d1ce2416c7bb8eef058a077408480e30066089c3b287630f561ebc38787590e62003c10980c1065e0e342d384670c03429c2dac06907451236130805f010212342a3c2c503ba089c3b287ab0eb24782246cf711cd20694130840981d247e21c1c53d01810d4e81d90951fb641a47478f911e02017c12a808103ba03a40d18109006608b411192790eca1d8c3b485a70f561ebc3ce870f0e3e1cc4396800f00e2030404d835307061234884910f22ee44520bfc40902fe0cee7e08fcd1d9e3f1c02f826100fe08b493b417f881202040d2833b034a0204130817f20b63ddc16281dd0212150e0b584898622089a0bfc261034a05fc187854301d247e42444543834a02047348e51058a4d3c084877902d51226130805f01023dc476282c523c208b493a8224881310247e082af1ec1102604081a505f20cee81390231eda3b6412b82c5021208b40b5822506234bd43a642f9834a020402f8261055e3ddc7288f711d8a03a416281dd006608b411387650ec61da43d587af0f3a1c7c398872d00e2030404d83a508ce12342168fa705af03fc252421b84c2017c0d2934f04364782168c6df0dda0cb210dc7590f561dd210ac1bd02ff05fc10a851d15be2c741768acb05ae0b6c375868b0c35085637486ed0c360b5c344852115962b7c1768b1c837b05a4817417f96322ccc57385210a3a0bb434686ed05a22b4a0b4c2af1f0504f60d491f8821b481c04e40bb8f5a1d1a04ec3111b7602741888db2813b027418881af259602ec36786d1011205fc00e8029042a09bc19d40bb813a056c8ef831125961b4c05d86d9065a04f420482f90d9e1b4404481af02fe040c90a8085021a086c0de815302d233ac09987430f4a1cd4060848901ca3292244cda909a6369a19cc07f01ca08c401e8096862302ec04e800702a231ec63782f9810a06bc9008189030248548ef800718ce316494e8c5518ae095c02e81a900760b0404b87290f5e1cc40608473190d0b06003822d18c502ee05d8067013a022436786d1035e0ce2158c24d042303cc144416380560df205dc09d000e02ec15886cf0da202240d7817f0206005400e8029240203f490a92cb23be1b5c33986830cf61b54108842b00f6072410d8163062245d41fa83dd0b3a118c2e582c104060be497b8d351c3632bc943822f14490c4608686d70daa118417c8d831c3633d47068caf010606a4099846f01ce49120b1c6cf0da202240bf801d2596477c36b86d504d60acc06f8461090e058c188813c8437086c675442b800e31aa108c32702a204f400386d70daa318463d8c5918c60abc20386030422323c1598460867735dc3018dc885830b046bf42f9827a0be42038211055e351c3018d6e8623101c108421b855e353a108c21115b5043602e805f19c102c603391ca813b0cec04e8db30a860276086809d02a202c409e409d821a0274215410d821a18c2085c1e304de48a204ec10b091218c42a381511b9202741888dba813b042c2a381511b76042c03386310a8e1b6496c86d50b6a0934022813f01fa4b7c0eb8267043601ec04381c9038202b46f0842d08ce0e6404e45b581fa099c142454781fa099c38882888913001c244810b0a8e0acc07e826700ce1804318810d0b6a011409f86f3085a4b7c0eb8289013b054412e81a5246a07248f78229260a1da43ce874f0f2202749bf8335081916d607e82670db21b5496c85b48e2f06c406f46f38d0619cc37986d525b2167c2a382b301fa019c03d815325be0fe438ac02d06f91c46003832718d51bce13386cd0b82191a318c00718c605446bb460583c6080a300c47108d237f22e1c3b124cd16d612682848b6348241134547890e34fa085c10b0677342c003815118b5042e085833a8a87001c0a88c6e8a83018c024807a842308441768b0686231b3436882c506211426286866e89c3001c91d44dd81b64b9a085c0070216122663d81511b750e6e076846d0181042e05e810b021a0e6c28581511b8510ae36c86d302a20cb2086c00722f20b14086410b9b16142c085800702a2318a209c73501810e6e0a8810b8db21b4c196813c817b001c05e810b18b6346c0d8815319be) (ReplayFast.packedGroup 6 0x2ac94c91f303022d92637c46d216931ae236907e98cf09c43264c63898a04a2630c1e503f9316619f85b498af052c77c488f8c7200cc77c476f83ba4a6411382bf060519ce339876f01d201d40ee825318ae052c77c822d0066223a62bc6730ede01d462b80e903ba017c12980830282055462a822d1d7e3b147878107006a12240d1871b0f0e4844384846724e20cbc26b85a70b6a3c1262ac1dd04a61e6411185a70eca4a5c62a4c5783ba094c77c8f37045a12249c782228623059418882268ce71dbc03a867300e12d1694b806e8e330cfc1ce4673836603a40ee82530ce6013c5a28c5718b24adc0ca814d04521c64111830f0eca4a5c9a48c5b81e2001c6dc90ef08120f248764c5998ae19cc027889101e207741298f37020e122401a871b0e3a4a648f98223044e08a4055818116c1315e339804f01e203a40ee8253063a052c0a0815518b21d5c8f692730e46088c244934918ae08a47a983c9015e11447a84c59912203c40d980e903ba017c129808324e2169c62a871b0e3a4a648f98223044e08a415f80ab060606041388c59020e00d45b04c599e3e3d5c0d1878708f63d5262ac0e909124d2462b8f5307920edc7a891771e9119ce4489009112203c407481dd00be094c041814b028231543398f251ece06041148107091200d40d180ab0e361c243c3801900a24844233901724e20cc42d385b52031315e07484890c7200e47a24c5583ba094c339822b1e4a041c24480350e361c7494c91f316cb089c5b0c63d024d19ce07481dd04a62b5c11186731e492d5619883928edf2d543b74409815a10240ea4b5b88fe16d25acc2bf01ba0c0a5abc455015d2d5609f815302a23e0c87784d321e1092624380de848b09243758244969705240a58e7e8edf1dbc73f4b49867e0f541bd4b45809e03c4120819901551dbe0a081551ca23ab42698eae8ecf1da48fd87668e33094c041827b0e321dbc001888a967b0e941e583b320a2410c2cc8ae7867e0dea56bc1db006e223a565c62304952b1601e81db012e4bac1114a25a71e01ba1a2c34506861a3a4cdc1a70f0d24fe31c91f70ecd24d635f82bc80eb01d4817490f84e20c2a03ac14102aa01d47b64895851e0a82448c0e904a600dc11581db111f088c3b2888ba52e18e2442c151205d01c604e807090d7060c3d347afa45a12223d6c4b10f570d6426345f98d8217e23d4c4a9081212923d3c10702fd03060d680c08e33094c38c47a58032465a087c07f021d1c2e030870a8b770d1c2dd417f84ba05fa3d1c08326091e860758d548f3f01fc985479d8baa46ba3cdc0fd23190c260348308866f01fc19b479984b649e23cbc3c9234d1e3e348919080e7016c039406f80b601ba0b2c08102c9082e02f820a813701fc04d42238106088a0b3c08102cd05ae040816a872701841c9409780fe025a207c085081d083e02f820e8427017c109420d80be0832099c05d02651036042840c88230214208409980fe0262113c083044d1c3e3d5870e8f1b1eac3cf47878f5a4cea384c7ad0e111dfe3d687a28ef71eb43c647798ef61ea23bbc77b0f2d1dd63ce87a68ee71e743d047538f3a1d4a3b6c7a50f311c363d7870c8ea31ebc3bf47138f5e1d42007c713001d1c3e387800e8e1b1c3400747098e12003a17bc2c5034a097417b476980be2d223b3c10900ba485a3b1c06725bd1b2e34886ca8ec31a448cc475d8d22466a211c08b084502ce04380b2815f021c057459f8d26167a212c08b084910a604584288c2f1b3430b421980ce086210bc067042d0b5636882d48d871a44361451b8d9e146a30dc6cd0c351476367851c8a3f1b3c28f45198d9e14621cec069073904d60328134815b021c05640ab810e02aa2cec6930b39169634985a48b431a4c2d045a38d26168a30cc6cd0c311876366861c8c2b1b3430a407b80c601ea362c6910d891b2634886c88d8f1a4436342db8da20b6a169c6d105a505e6044817882ef02240bb417d811205f2290c6cf0a410e7e034839e874301a41d0475b880a04323acc00725291d561a3919e8e9f01248c3474d81f6492a3a5c007191d1d260038c868e8f001c6414745800e31fa3a1c00718f51d060038c768e6b001c6394733800e319a398c00718c51cbe0038c608e5b001c62c4729800e315238fc00718b51c460038c6e8677001c645407180e20cec38847198ec2088a388c14121911bce31286ee8ce71d943d5871f091118c672281831c790cee038833b0282422219dc071067612322a3c57f005d150e22884a4891b050483043a38e0e1bba19dc08304ae0cec03883a303ba050409b848d0f561d9411382c51fa9123638f8e7f1e6e12260749292881311548bd43a380e20504817433b827e01c217ec629048d05fe04181a5058a12240b2407180e205fc112c151219105fe0bf8fcd204e416c7bb8081034a0b14084826103ba0abc11382250ec61ebc3b982fd0a7e42d20bfc17f06760e6e0a8906086770cec1c1c1511fa90cee0ee808304ae0b1411387650f561d0417c81511f050be60d2805f055e4c1a0bfcf6d02a601d682684d3209d01c60bf8071207642547ed90691d1e3e4486482f9034603a40ee808104aa017c03a8f4101e2476411482230676445a03ac10901d20774040825500be00d4949871b0f5a1c243aa9281001e0834233832f071a)) (q (ReplayFast.packedGroup 6 0x4c400081a502ce3c0401986390e361c749089299250a47cc9388227044605740b0822f026e026438490131e8210b4197856b025212cc1aa9109067a015c1be85af0b3244620b3c1a504b607741c192b71e8200d431c871b24224a643b49271044e1a9416382b6800301c400480bd02d2096c0ee808300be00040368227058a3c0401986390e361c749088787250a47cc9388167026e3d020b3c0bb02cd01b612d808300be1d94939929725424c3c31c934924e2119c01c8033074a0e1c2d38f030e323c12000c071001202f40b4800104b60e0c036421b8c42186a036c06504b60774041805f256e3d0408380350c721c6c90887870e1249c4233832f071a01b4887400184b60774041805f058a000411381810eca49cc972929725424c3c9a98639269249c42338039074a0e1c2d390170e3240620b3c10703061c240b38099025215ac1c684bb06aa0cf210ac86b1e6d05a612d81dd02d23e441628001044e06043b2929726a618e47b380330e6d05a612d821523f20abc86481090436404c0b493191e020e441a9421b84b647e415781dd0106017c01b93530e3648443c3870924e2119c197838b0b4e16d48874169861e104c7c8821b064e05a239bd2e51d89104e12d91f9055e0c9c8644383845208ec56b9012817b01c417b80bc844b15cc2ce40bd80e203f405e82218706396205ec009017a077431882251d1e21ac1108736844b104c112473b84d60a12209c1dd10d608842094631811a096c0ee81830e763a3c31882c5044e1d9492182f9026e394239dc22504b6077416282270eca490c17c8413827e052478f417f837a1da205ec0bd001207742098e8f02fe088408387379ca204dc7224413817a00240ee84131e0205fc11081071d8a04e475f4413817a00240a88413032a1c9e86481dd02fe041c79b40bd817a0604004825b03ba020c02f84131d1e38f416281a5010e089c3b2927324864c3c17c84671ca21c5e03287168827002412d81dd08263c0416282270eca490c17c813f1d89104e12d81dd255608a41118765248604fc0a890c905f23e0a10ac1a503463e4205ec181017a0022060d24305f102f6038826b04b60774041805f0e76104c05e8e8f1d623abc16281a508f616c205ec07101b2075405e825b0106017c09f81510e4e3c0478882c5037a030410a4727808a01ec24e80ac882703640ea807104d6020c2098737110a3a3c3938eb0910b152413592ab008a08a411f807b015a088c1d2842d0a521dac22d877707ae125c237846b227d104e03891151d563c3420982c5027e054411e823f037a12ac562473b84fa0c9c77c92ab1cfd1cde0418f011e261c9e16281a508de16c2209ceab25563c32004c07100120bde18f826925e1025e12f926a8013221473290232076097439b8ed901c62d644488ff100663f04004871b00de1c9c04c809704521cec7948b3d20960e9421681a500b6020403880fd16c20374233828108264c8417b4b6181fa129259ec053077e2cf481e473b80121cec083886b0252075c1ac81fd00ae40f25accfc10e6e3b640c18f29029640ba17bc30f064e0bdc09b81bc8e6f2d8403880f320463f045ac81951e521cdc81d8c6b84d20c7c1444737820e1cdc0bf4b6183022d664428e6500e240bc8118fc11aba356c193855d209603ac5ac91c920752d669728ff103b6020412e82c5034a089c3b29273252e2d622aec0f30f360a2c2ae8557047a08fc3774b59a5ca3fc401b805b261e01bc5ac904b08da413a000c0090e3618e4000800302fd0026162825d01764a645b08009044d315618f826925d11cde0eb81db0e6e3fc25b0c2c5034a05925acc3a501e635746ad832705120a2c06e8b49847a1ea2562c61915a50c0618080de927f193432580758af2186a038c071211201c403a90608ce715cc30d44538af2173a03ac0710ce63f52038c07100ea114c8134891845e2b12229d05b1f9a3bbc0a88e710722052c79843918306041c01980e303ba096c31c871b0e3a4a648f98223044e08bc5b0413b82763afa188c0c70605049e07d919280eb01d412a8071024e3f1c76781dd045a03941118765252e054472c82ad806618e2093c07500e219cc77281511cd2039412a812702823dc2093c0330c721c748f9871b0102017c0d18109127e1e1c1568c6b20f60e440ec812708a5090e83e84d320fd049e0c182a1024d01c603881510e86090c81383111ce11ebe01682028c0311fc8d2438f8b322d22188cfcd20b605040a58f771e6200d404081a30f5e042418e81b304b6077402f831100e61c6c908876f0e1249c406e832f071e169c3004311863a06cc6ce83a5112206040cc831116b21ea2448cc5502aa01444484c5581e202b40aa8451112342cc1e190a08f5303c43d447afa16203ac12d805f0c721c6c6378786848705440388891204639a4121845382963cb21c8c4672422017c10685a7072241dc2da9177065e41c401c87088487090c83d80f51f8e03a4040825500be021c0d981411ee2068c244871b0f0e114c840847b20fd114e233827101be01a483b847720fd090e0748fc70102095402f8c6b02823dc40d187ae8483090c12086ee833b03d40ce845301592246078889096cb0cfc8d2489180ea077412981510ce63964448814b028205547dc8f231ec23154027803509120414114871b0e3a) (ReplayFast.packedGroup 6 0x94100813b102133de1918329063a0c9c0678025245208a40458087002607f43dd87eb19ee0b14687813b1a06341267bc229002600940fe808719ee340c34986ef0c4a1fe404a8ed31d820abc76f4d0f843e2042686c7cb02be22da685cd0703fa33d2683c087011208bc1158eca9a0b3b441168ffa9a071f9c0f988089a03022c044851c99fb033c066808b061a027266fccdf0fb133de7f98f63055e3faa67ac08701123b1c7da822d1f6d33ce009802503f933be066802302690be617c824c99db087c1664ceb91da0bc44394ce78496338e06780c305110c26238830899c3004c012820299bf057c4714cdd810e0b1477381831e5d335e254846099ab008c009812e99a714c42884ccf806601bc98483369993235c27b88f8998f033c06182849987099c6574cbf80a202ba1adc9dd13920d6c4de4cbd8c6e470265bc21f059132ce041825325a132be0f18216994f1cdc17380ac994b031c2534ca18202129a64cc05f03b21c2264bc08508e61e1a649c0fd191f06cc06f4c8b864e0a0a643d0db077e43ca641c487074131fe84390c70366480a63dc4b10a2131de04491aa98e709dc1894c6f8a161032635c603081d068e0d1810902c9318e0208c628e7b188430b412987861314037873d0251316e19f805108b202bc313837c98af16641014c5580ae00ba5acc27f05c618a4050824a8167168c312862701652d5e12981db0456088a5a5c4790b560e4a59ec1b5022604d21bfc48306fd2b5e17482d2851703cc0574283851603241414ac5843e18bc837489192f617844ba488f885e1532442c5010d9521ae25784e909911e9e2b1858a8edf1c0c37747698c5e1bea3b3c0f5094d0dfe1a3839c86eb0dd400c837e8e6f03d405742cb85da0b2a393c07f01060e3238cc6890b3e167402b834306ed19ce317860a8c6315cc30a45f98a4a107428c45b18a4e05d428d456b8aee00ba2aec5310a25151e33682cc891b1a5c35944138aee15d401744098cfa168a1cdc0850106182a1c8c2df0ddd06fe0e681bf01bd0e3613b8234830f048c0c3438b89da1aca1c3c29105990e0e042807f07050e16042808306a50e0e249843a86ab020403f818486a71594306434b896214521a4c08701e2037a19ec01503f90cae292851e864b0cfc1e991a4862301440564309866a0ee411342f98d26080a163c5790c2908fe01c83ad044f0e4c10ac2fb00dd06f60de90a90786427a0dec3ad076e42920d0c04501590676314846282ff03e40b0c04b230904ce0d482af02650576073803f086a026a09dc61f0ce5030602483f700f502f606e84a481731c6c03740b787e217e205ac03700dd01c62c0854680db0d2c1a4868e8013020c12e82c50b61000603880090002038405c806d016a39a407580e320f63b947e38d831b0202dc7fb92e5009e04ec12140b78182076483480b7091a3dc205bc2af05f247ec10540b5873601b600080b701720384004807103ba02f400380eb01c601b46898fe71d9e02d4791804d256e065409d819d045208f4140822308121d940d981b102964a840bf8fda816b021c01a80b504d20c7c0d983090ede3f8c38d8073074a0eb41db8fdf1fd211442ac84a0816b3f6c10a82af020a1da48fd813280db000405e80e301d602e4004807100da3c3462b80b51e02030618f826903bd02d60ee82c5044e1d9492182f902ba05040b0406d800202f405c800900e201b405a8269009a0c7c0d992b7032a052c3b7823d0476402438d814d006e316c03940b580da000400480b903ba4adc11482230eca4a843b48137029606f4864406d800201c40608001017a03ac05a80b9001201c40d0806d1e6e041c01a823f2191090e0cd824305030cac19286ee847f077402f82c5044e1d9494b92a10e1e01cc938832f074a0e142d3822121c101b60a080b901d6068405a806d020e00d411f8dd3064e001c07082810aba028c14542819ba6038409d855d048706648bd82890516037405484a6847f077402f82c5044e1d9494b924325421c3c03982f924e20cbc1d283850b4e3e7c110c47f073901b67a0806d1e3d06860ee9115058a089c3b2924305f23e9c0a090ec817b08840008071018202f209dc23f16ad03060708c6a817b2d2c0048001017202f4393800903ba000405c80bd02a23a3c3d38e44817b0604318813b017a04fc73f40bd83ba02f4060413b82820544060c1dd1d1e394416282f925a6089a05ecef9255608a41118765219203047c1406d855e1d9a000c00120c205047b88155048500060048071017a0004036813b03423b3a0efc1010511068601986390e363f540ee825b2532088c1148269063647fc3b7413b80da3f54079826906364ba47dc826904b64c7c56b406d80da04ec140406d827601b40ef81a104d2096c9a9871b063e1dba09dc06d03460684134825b06361dbc38d93530c7200cc01a82c702763b12163c31b04d24ba40a08f6680db0b1c036828184d2096c18f81b30ede1c6c447406d83ba096c03682230452089c15f826906360c4414042c7863e09a410841df98aa4022000c0011fb6077c0d4821483bf02f400081df001108567b081411fa9077e7ea8fdb04b6077c0a08f60800301c407e800082d300cc1df843502cf01bc04cd3090131058610a8ef882bb3b144358f1e800302f4004825b03ba020c02f807102d2))) (q (q (ReplayFast.packedGroup 6 0x19c42a48638a9a200a42ac5710b9d2126008801f0405210e06b80c509510be637382f88e171c2c106484185be0b5241ec1d904c6083205fc393017e08323cac497168a1e521cec487073920de32085790b9120ce224882d8682108a0f5c1eb245120a6170916c904701740d592d08427096c109480f80aa0df2309c0ef00f50d3e2428613069e1092404c705235120161ff8b5b08050a9633582a48fbb15942c447db8cca13223ecc58b0cc61ac23eac50f0cd2181a3e8c6cd040e09c432346978d2e1aba3e3c5710f8d1f3e2b986168c9f1594303450f8a62143a2c9c62d0ad2181a256c2e70c5202a412542c386d20dc40174163802a058a047c2ef062901d6045807480031fb43de80d1019e033404787eb101e0004195830d0c9e2074178863521a500063de808f040a1fac40786a50fda0a54000869105c633f404580870046009416188090276189c408824d053e15a42c9868f095a19ba161c80f0ac60b0c3fe47cb865a09d432d45db9cbe40ac1d6902c811f023c2ed47b3a04240bc30190388bb7205c68186b0811f1ef42ea85db011e08143c78816811f176c047878f8bba203a047c5db0baa033c3de80d1102e203c381832b0bbe193c40e87f50c6a1e3c04788048bb71fb43de80cf019a176c354830d102e0344067808b0bc21fac404881d02760bc4408864b0c5e434a2edc7ed00020b8c04385db0bc22024313824d0fce07b431e45db8f7a1754102881685931aa4102c7030d89024e7b99025055e420a000c0010fd9023e29a910280031ef43f5808f0e0a000404985010d8e0cac42085fd01a2033c06686a9107a193c18688490c6e0bc486940938f7a1c140e780cf019a024c2ed87d9043e0c343ee82f120b9024e3de87050112024c0af85010d8e0cac7ec8205043e14fc48c420581123f0a049c7bd0e0a0b24102821f0126176e195850d8a021b1a195c0d1019e022c33e86a91a31024e04580890126238a164ccf519d5081614a82c88003023c0e787eb00021ef442187db065614a41028d0111d1081642181cf0fb60a540af820519da244a102c8430116021c0098025011204ec3108909233a186c24e8579115e24342f885db10c608140f98fba8657021c04488c3012a33d4474815f1d99023e000808f10861fac14a88d90a1a0cac3d989130c66246a3e3c5eb0b391f0635285690cdd1ece04586210c3615842bc866f0d4a2432195c08b011212b4258832b11d118ce14a82f1196d143606880c3094e1ef4000808f108623fc46188d90116009c00984930a1a244c09d890906fa0d7c86c450d843e418a0cbc1970501023e0e487eb0f7a033c0668089011e0c342868fd9219e0bc4675815f0fb9143628688df0a7e2412286c52f0a6a23b2205c0252451023e0458089011e14720c2c4930a99023e3de8703052e1b1c2738087004e004c292818506ee023c45488370faa234445d8359012a12bc6968ee1043e23e20c2c7030a061b1a047c5250f7a1c0c14b86c709ce023c419882d095e131c1ac85031051023e29286e90f7a1c0c14b86c70116021c0c2840b0d12186c04787cf11ae025410f8edc830b1494459818510d5102e044808b0a410b36273854e85330a7c34742978116022433f8520830b14943e5812310b1023e25784e910d6131c281808f02461f2c1ac87c6811f21641ac8854800333bc04580891046346c0e480010f8221e404788730127148c28e408f90de057c258834b0a22023c43680950309023e239815f0f66021c03e80890a52143443e821f08163b247ae82cd011e024c0d5866b05320a5c304870d0c664c3a000c823039200043dd87d1116e087c14a82cd02be340446448b78d3a0e2a3e8c8231a36022c0e988f9027623c4691885e8a1b022c09d8087004e004c3108d0a80031ef44118d1b0392022c66485230a52000410f850d0fa234d43e5450d852a087c65b82cd05d2345c68640019046346c3de81c9199214a429186e9052a1a74000808b0f9e1f443ec84b11a7d000614a8087011200044608cdf1a29000634e80cf0116021c01280890276186c2b08579042e000445b80950cde3b3428688c911c217841af8588916f22cc33784b1116d332637482950d3a022c3ea88d11992149446f84b102be34e447c8d3f8c3615843374d39852a33b2664c7bd0faa22ec04a88d10116021c013801301123b74766821f199204ec478837d06be3bd269ac40720c134b6045813b11e2349e1af84c69a4707cc31e4d1f8a5a118268dcd1110de13c48b04d198c9a187268bc2d1012a09d411a4d15812a3b32689c62b0df5344627b8cd58d361aca411c82310661a7466a81d3106d33d62918d0099ab13dc35947bd99aa1fb467a882303921ef2685c46308c212741bd47bd852a20cc3de882119ef048c1514cf5864e0b8c043824b048a189c6704cdd851e0a8a66ac7ed0576205c67781c919ea33dc3dd831d1a26057c400852319aa1ff440281551a2213dc66e4d078bc2202267bc0cf0452030c1428cf69a071a7434c887a999321f466f869d0a4633243594cf78452021c0098025063a33dc1628d0f03fa341267bc229002600946854cf599de08a467e8327063a33dc689821f1a0e340c67a4d13819e009491480891eba3ef47e282af0fd533de0e48cf69a23021c7958edf03061eea687c22f04563bb2681c08b0026) (ReplayFast.packedGroup 6 0x6f4696806901360e9406b80c5002243a41e58059a672438a008c1bd00d2026c69683a50022007c68b90e301d6016438d935318ae401a02cc09b1a5a053c03280691f0204141d281bd1a2e438c075820121ce06ac236845905d2156c2aa8db700c61d040628011017601648438c7f063e0afc6a586ef059e0b8416f8fd30156068c0c18ef680b301a4033902d00b209543d8445980ca01a47c08067205a01648638261055e1ed491e420180d2026c1d281bd1a2e201c87141bd80ca01a404d8f8121ca134c873409b80d201944398155013606668548f750267134c855409b82aa0e940998cb7029e34b401a806900c61d0406280210022026c10081bd11ae122438e87131092244c0ec890508ae11641bd858303ee08a405581990dde0ca61948934840301a40318741074a035c06280111a7e24346a384a3194e45ea04dc20101d20e94034806700b2026c48683790ba20f34824913d04aa122438d853d22951746074806900ce0164823913b04aa122438d853d228d0de6010801108820dda04dc20101d200d41d280690ba2235c244871d250a1c4c424891301363c1c1e48f08813707640108011013608c421681f70b060de22e8c0d7018a1294220842d01d200d431c871b0e3a4a14424888b04aa174404dc0690136346c1168ff48ba301a402c8f0b1e0a14f60d58c96840303a401a806900c61d041d280650022007c7d183c9079a3e8431c8fa50e3a4a140de8ec311fe10b404d8229046208047b241bd996e035c06280110f52114465341339a5a01a40a7813302aa35120b5c277063104ce4398069074a035c0628d17037a17440998d23094a189431481d302d620e4417835d09d6448a0b5c069112e13ac68c8f08826717442ab806900c61d040b58323026505ae0aa8cde826721cc03480630e820e9406a80d300ce019402c8155037a03a466f8d551f46411c082848904aa1c6c39f80bb02664444421917b059e451c7f281a701021e1c29e8303057e05aa6aac3c300d201947cb84d3224935466a883bf078a45126a8d1210796449a6a5c0d5018a008400882870c52189c1bc4d47874a01a4486844f19dd35166a283c9078644826a2d123077e4502439c32710e534fe486845119dd34e61e28de29a6b020c0ee870c9a5b018c03480651c9e34d469642cf81a600740c682cf02ed34d6031806902aa39f2696cea709a63a92691c0d7018a115425248f1876223c268dc231013534562b8859c84031664100414f9a2a05540a745b98c6a16e268acd15074a053c68bc0d7018a4ce268ac14f1a2a053479c4d159a2e018c0a783b31a29345e0a78069029a3cd268ac14d1c851c163828e7d07864352382c3b7075239ea0a7c0650e0a345468b83b7029e052c790414f829e137c68bcd1500d2019468b814b1e39346611690789a2f053c68a84d300d2052c7a64d158e0a01a40a780651a2a439426f8f869a2b01a40a78065076e134c7c04705829e01a403187051d4a019426f8e528e0b1c140a74d0d876a0f0474a470580d2019403184cf09a6393a191c70506461bba685c3b321e5340e1e490e299df33bc89183cd224d33be1e183c52291337e6ff83c31bc524661d683b9076e44da45dc3b707660ee48a8414f829e246445d8cdf076e052c87d4ced996e37aa66fccdf029d33ae12d9270889f035c062844e912f09dc44b488b81d201a40338fef1dae00dc118888b066d337e034814b21cd2326464914e9177246445d4cc99d520ea474f4cb780420044349837a889f113c2524b5b807e08b40874b458eb61d0a48dceab086638fa48cc14d029d199e33382a291af01a4033904711ae4112489d01d0792406a486c90d07920f2c8a4490da2820f348a24905804200441bb414f80d2053c7a745d1874a210a0a7c14f100617441db83b31eb615647ac48ff81ae031425245d180c639220a7c3a501ae03140318549092a17440a784a91c8d053e2a484ef029d23c61d58e98829f12542e883a501ae0314031814f09523a020a7c14f0ba2018c06b80c5074a12542548eb28d6b15c42cf45d191fe17440a788f08ba317442ea8905076e1ad4484c7f3102524162778495074a035c06280691211174647f88f1092a0e9406b80c500d2174448283cd029e24262549140920b13bc034814f229117461db83b911fe23c424a83a501ae03140a784a922a117362e8867d0b9923fe24a83a501ae031403488ff09523d2a47fc495076e1532478c495074a035c06288f109523ce2478c14d092a0e9406b80c509de12a487948ed875a4362424c5991091222e445872a8f631ec43c348e9883a1852470c62901521192431c1f30b1d089e4608e7c8007003400182268fe7218c3f98807892a200a3f9c8070a061fca46fc7510e3923061d983bf21a9202e31386ee900f2304431806900c63ae48a383b3091601a403187f308020fec2f785ed0baa0d44403880b11b3158c2c4423f866208fa46bc06900ce018c1d783c91cc522de06b80c50bde12a2431c8b70576218c460806720aa01947d880d501a61fa4157830b223923260ef90be91871d441b048c1900613a43fd48bb80d201940318eb91caa135c75348b790c643ec03490e700ca22ce26b8f88915f439c2db910291531a8c37c487d8c6a1be243cc2ef237121ce06a80c5051121be29386ee90c7139c431486d80d2)) (q (ReplayFast.packedGroup 6 0x4572659ccb308c5384607a84a89c1b29146398b949c132c548b38afc9c0718bc4544dfd868210926fcc4070a1d37d634986d1053615dc3474def880e1f526f4c5351bcb1a846efc62f0df1376e31b8ad7238137662f486c89baf0a341504dd58a7e1ed26e9c62f080e36cc30382e90cd212ac0ad916696ef2ddc63f8afc9ba334fc2ce4dcd8b9e172c6e4c4872349370e1e38436961331fc5844bcf8c4a2f3a6ddc6930c4a20a26dcc5d50cb5143e298855d0a1e056c3328d770df936ce31786070cc61bea6d7c123054d36a628187609b4f13d41674b6f8d361ac2483cba3171a2dbc48689069b47177c3304d9f89ea154a6cdc5350a993656274854e9b2309dc32e4d8f8a6a247a6c5cc011b0a304a6c3c34108513616298891e9b070bbc9604d8183e625626bfc53110f135ee0f989609af31a0416a4d7785d212aa6b9c3c707820ed48904d6f8d160b4a6b5c2ef0625359e0f989dc9acb07cc4a84d61960e23bc5fa48298da220a26aec6371ab31a7c37c40ab81e202aa6aac6f70625352e33886750b91351e0bc8d46956315a4554855b1561351e18584aa9a8b005c3b1456b8b4a167c1b9856a980f13c4603478d8f1a49aa272c6a1095e14d42724d3f8d1646aa69ac1ed0b3d1a6655b86371561176634c85d89a5b07cc44a443b8a4e0b8421d476f85ba1dba2b4c5690c6e181a691c04f0159346e1478d0e8fb713b43ed86b29a330d7c68bc1231a2b0a8c33684ca9a1f07b415045d98bb21ac261ac4e91869153e29a854e9a0b0d1c241842499fb2c241778c0499df06bc0d984aa99db1a8437e43918da20e4266fc47d095132de35485d29967479c23e8464994f036c1854c978056479a649c2e30edd22b600388ac922b14d448a48438d36210a24fc49f01bd31160108c44990f1a4438086ee98ff1a8c17786fa98af06ec06f4c4581ae479a48cca9b12322a825e1c4f709f22f0a5e7c36d0f8d2f360da811302f12f2e07f84a8979331442ad8c2e9233246455246678cce1ac25cfc5e90ae2244a4ddc5630bae162249ac5e91a29247e34f887c92331f5454e49138d521722486c635173d242631a8c12920f14c424a91528ab712c428744e5898e13941d3854c8aab15542ad49058a7e433a47fcc871d0523c600c82028edf1a443b748ef851e1f02470c62d1829235e24a8bd491ab048c43548c9893a13fc2af48bd80ae119245dc37303f6168a451cf331e7e1bdc79e48a18c6a470244bc1af01bd222e1b9846490e706bc0ea484989ea13dc5444847895e1f02421c4f10d651e5607587948013069400442f98dc60be22dcc69f0b7120fe6878d048c8b122c322483b8c46091a41cc03d1a3520c602f8d34905f0ee44784827923233ba3eac62f0fa9201e1348c9282d3039c0b447a384ba1e8a3cfc0330f3d182e293860a83d307a410c444f88d2113a3fdc52d11c11fde13591828f4f175c3d3433781c60cda0bdc6cf0da205f401586cd02f6036c8f381b7013918c630f86308c27011430947b78da233f2001c5b70005182e0ba851c887705d428d83858d1a46aa11bc08101060e1a11ac7e50f6e08dc11a838303a60e1211bc2350f6e021403f82370c4610ec21e835f11a908de11b82350f6e021403f87270c1610f41af8830846f08d445186230c3e01fc0418827046e2282305c43b1076187c41f443b8c4e188c483438580fe020c47b86230c3e20d411b88ee846b1edc11a808501060e1433988470c4e242a11ac0850106182c042807f010608d432a843a8f6f021404187b70c3e18943efc8bf0ce623123dbc7b7117a18844838085010619cc48547b78f6e1f7c31487f68f6f020c03f823783e608da3dac6a10df11ec613393568f5300a400a82028f3b078c10c47978ae6187c2cf470b81d2000e001870a84270774109473f80a604ba29ec5e30a79191e2f185df0bca3112322c3b31aa118e62e88bd10c5a2f522e8c6350c5e2f322aac5550f39156e2aa8eb70f2e3aea2aac8bb1219150e4e0853d8bca27fa271c35f06ba26ea251c5d70bc617845e74489979617745e441a181de068222cc57d005d113e199842f08190c36186830b05ba46aa1bcc5bf0739053e02183bd0b0e0d8a05dc91d125207cc48f40658c8a0374323405989da13c44664011851e19ba003c059000e00440a7806500ce113c1db8f6f07723ecc1d68f9d10923da40ec83a500c61cb41d98fad01763de412a848906f21c6a227c06500c6394c2678e5486f348441c4820c8647062c05642cf8962131a100c7570419001e003805982aa01620ded2fb262e32ca0d1c7fb0f6e048c3f14007802206f41db83b3000e137c8a7400784020e9400881bd076e0eb4676814f000e041402c855708b20de40d1844f06460b3a22cc1bd00220eb41db84df22690b3e26f801107720ecc0a78035076e0354033915720aa3c5c8a688c900fe0cd4244871b1932212480f42018022137c4848011037a0edc1dc84e30d5d06f600884d70022018c26f8eb880b30044032806300b2392c26f805900c63a120d1c0d7018a150a05dc44f196e035c06a80c503be12942548285089a202204dc4410949016600883b300ca01647c284df21e9016600883b7074a035c062806500b24ce47c34059874a00441db80d7018a4ce400884df21f500461d280d7018a01a4696809b037a004446080588023) (q (ReplayFast.packedGroup 6 0x1754268815b1c8e0ba411cc239147a28ac5278d7f144d08e611c85ff0d461bec4868e1d0ba117fe58c8d8516591346268856d8472293a268ccd313d508e646b915f174508ce0328283170a28d460c8c1304ee18d4849412593f20b840b28233024a08e44fa862f09a2374c21d8b150d460aec37d820505d235e2268c2e102ca08cc09287031b7627d43178afd0d4635dc37d423982ca17bc2ea81250e0636ec4fa862f0cb2273424889be824b049411c84d108760b843178b771ba6183227dc2e10baa10ec317865b087a28bc6e98a3a89a308cc17084ab05d2383211cc23302ca13ec11c8b99120229241b982770baa17a432d84cb8c5a30ea11cc43b046608e4069c37301a603541858e468473392c0b2823309f60b8429686250ada36ec69f85e918c218bc2d184d106a212c42658e47023a0ba40cf91c108922e4c11c8a428adb23345198b8106e618bc13b8db889f7291447a8c3f172a09dc1b985d50bd230e431a865a86e714b431282e11ba20db41b98bb71ca113e64ac843d84ee26ba119c1c902ea056c119843d09f213ec5f78e65184913ee27d8b89011e2c5227dc4b10696459c2888e0916ee1bc427d44f997fa2f6c25b9166887b30246108c3f096210f2119c17502ca36ec4ed84f9046618bc2b685ff0c1b2e2463f8b148bff18bc0ba82e10c4a392c0ad8089069610142ff8ae1113a1a8c72986fb0b3e0ba472445ff8a5a31fc43a8a211ca608e613b82388adb056c268834b080a15b2119c1751c9614b4312815b01122e644808a49184a09dc729834b080a08e43168603187608cc2f48d348adf18bc29682e11bb609dc11c857111e6394a2b6c52d0c4a175432c848b0316118227dc5ff002113e629681751c96056c0448c21148a23d461f8b950962394c13b85150a2210146aa82398c4a197432d848b0baa11842cf808d03da08e2268ca3b171209dc2f486bf0506019484944cd892615420f8c4e90aa507be1ac91b682cb10ec0074125973205ac524400f801e0494556848f153504960078125154638fc54b8ab50962386c55f41259c7e003c0b281ef03e2049427b91611c6d049627b812483e3385454641ef954213dc8b08a5c82cb123c54e403b9566374c548400f9c7e00ec00789ec82431e342f3400f824212c40b284cd001e2754203916b0a9610dc262866c801f04840b284cd0962060415f8bed11fa23ec523916b1646225414781f103de0a8c268800e899b13a461e416582420b8426684f91cd238540b244f997da374c62044cd859e30f46288bf7179214c444741219816305c70a8be0807700ec0908d1113b112f636e85a48243123c5fe403b9c7e00ec2478120897707b42d044b58ae21682259c2e12355123e34d838a887b14fc28841218242272470a89e082430e940c08583057e233c4658a3318122f6c2038b0b051e1a7415182a103e207bc0078669097612f43068709045e1df41b2843c801f45ac3379167034e15b4083800e807738fc01d884902422a5c5448aa30f5a2ab2090c03b1c7e2124090848f22c22962247c1250f5a45845294125a2c22952090c03b1092458452b403b9c7e00ea048c4f50f5500ee17084fb00760b8409084f9177e2c6c61788e511ce28fc5f48c3309ea0d64247828f098e133421f854d086e19a425984b5024a0244239853b054207bc117870f0c1218ec93544f99cd2059427c850989ea1eb227ccbd71cb22f4a0b2cbf717f62c1428786a30a620a3c28485ff0df1048627b91610242123458e412189ee4584167812106b22bdc72c8af482432c1c57686970a620ef42a6403b85c213ec0c082bf09f22c8c5f68bc5188223f447d8e43184630f4738828f06b21a8c8b5866f080e10f466b81a70ade15b401d8121001f0594913800e89f3395435984f917862eac6e98bba8d67458457e8af10f5a2c5227dc6b309f630145d891bd180513ee6068bb309f62e9c5dc4c0d982e2f846fc8c1a97672ecc8b08b111bf22c4a5d9cba717c51ace5ed8c0b161630345d98bfd1812101c34e86b325ae0f046e14e7f951a2a6c48ccaa1080e2462738cbed1c86308c8b38c3c815f067c07880ae9cd3334c1a58bfb080e3142732c4b122cd398e00b802d06ed2ed65b6835916e92e9e24684fb174e2ec46fc8bb49cb3101c2ad4e55978e309472a84f9059d334e2588cd29cab2fbc1ac8bc69ca715dc2ba8e2c9ca30b8469f86250b3a167c1b581e51c59222e2968625014a222a727c6a30df5392e2968625003202941b98cb29c9307f414d82d29b17362c60c42b5851e1a7415a4e4785c212aa6fac52d0c4a1a4c368868f1bea0a748d191e708c2021c71280d31c8b03541854e43984612c46054cd78996302a424c849151213bc55a484999ae212427d8a8099af2a1427c8a9c976f021c04580c301a2335a06bc0d709d213c45db4e3f839238fa279ce2505a5035e27984ed01ad13ce60584f3176538fe3838dba988b0984157813c81af13ac5e240c5818a035a5dbc4ef176d035e06b8c450952116a42fc85f10ba38b271dcac10a622aaa71bca5d1c2a2962554ca15155629c45418aa904ee125431690bc9c6714d42978aae8cdb19b41514b31811212aa336c66d051e2cc2716c2e11c4a00bc714c1712355389614d829d005d38860448087033d387624a915e96632c6c5828b311c3714bc8b54e15880e) (ReplayFast.packedGroup 6 0x17bc2ce85770aea217a01dc0af00220b8401d8ab6815f024400880af06da392c312800f05c217bc6e8859d0112394c71987f2815f02bc0088aa5002212c454c8e3322d502be0088e7f096214c48b58e0314a902460078011015e17a404887031b7639fc0628a9115662a9c55b8407156103160628a95150e142455540c592e203145458509153103163178531018a14246ac8a92818b37bc53f4091815e17a42ea8011012236ec35e80c5156629cc50b8699047103160628a6f1426387454040c58506019406980c5150629c45558a1509ea18bc13b90c281a701945608a1d151629f455e84f504ee18b486140c58506019429880c514322a1c53c8abb09ea09dc31a90c2818b019431780c509ea4562062ca110c1a29aa048c0af0bd2175400882e101222acc27d8ab68123128414180651552024453680d3152902be00880af023a14b47258625176e03141b58125156e2acc5398a9d142e217455383731c4a056c1a584050add04960578011024a284c5508a81154a05945374125815e0474312852d176e03141a88011024a2aac5578a15150629c40b2c4950c5e3642092cda70022214454583730a62056c63d411d823a0044548811d00222a3c08e80af00222a64536853110f2295208ec01105c2047455b8ab31ba62a9a08ec11d012324642848091150d04765578a9b09662a0a057c0110e0636ec0578a8515222a74553835909d60b3a057c0af15322954547811d152902be05781250a122462092ca8b1bde2a1a057ca9b03de2a0a048c4070962143c0488a8a802310ec13c8165002208cc09282cd07361c0c6dd84d102b602ba268c4d126063002268c4d119a614245ea44d198622ef4259c4f509c90b3613c81251c2a37a44f7427982ca004411981250e0636ec13c8bf917be2c0c5f386a3051e14c425882e10cde1bf42b082e919a6056c6bc82cc8737140c15d875c84f31c0c6dd82e1073609e40ad84b30cda2be429a8e02896712cc31784d11b1e2f92268c2e11a7e14c416686950df112ce5838beb17ea0a3c258863687371aa415d820484f309e44e584b10b52358213ccbe30b522f62119c1650022049421d87031b7617bc2f485d5046609e424986590c5e18b450342799b16124c32c8d9f0c7108ce4e98233092a1964317862d17e908ce5d48baf15da04762988e02815f0b8469f91ab051a0a8c150811d03da167c2d086e9015e0486028819e81a7034c20384930b26457c4ae40d392a609dc8af865b092a18b45d64011887608cc09281650022034c2d385710d52134409089ef0b4e15c435481211c2a2df40b58a3082431ab42c184b30ada18bc1cd8609074a17fc5148adf16ea22643518e0309261bec29d85390cb2197417982790241182631785ff14522db45ba8bb509ea125421f84c70cba19a411686088bff31fc50f869715f515b65bf862f161112ce17084b302b60b32069c011024a034c2b6866d0d6612c42ff8a4d02d62e822ffc637051e17fa31bc7c10bff17fc583456d85c21afc378869f0c6e1bec17484ab02b615b23bec2c30b391bc658b8b8b0c5e31fa35fc50f0a62101c6ae8b7b10f22c02359cbeb185a29045c784930c5a364234bc4931b2116a6287853119a6101c6ae8bdc81a70044119812505c2189472580d3011205b42d4836d0b3a1a2c7298e4505a516a6069815b011203141a885a90d2e2f046168a41171e125413b8da28d2f392c069815b011203141a885a906d605c40b686250d2e1a2c712859f1a3621c234bc62505c20b4c18580d50ad607b444a8ddb162d16a62d4869709620b3c27a8af711de2f4234bcc15170e28e434b8bb88b5314c46698d5d0c5e2c3c63f8b82818b392c2968625018a394c2ce456d896615b42d4828f1b06211c5c545a9962e14d46ae456d97fe2dfc67e8cbc8967143c6698531080e2dcc43c8af8802308cc0928165002212cc5d1816b149d12ce35485710966056c35982cd85c214c42b686dd059a1b0a2b6d1ab0b3e0a3468744d182ca1aa4436857105c218942968e4b179e0dcc2cf859d176e05b41b58e2d1c92078c48785ca802315b46c584d11746293c5fc8c4d18622ccc13b84930d4a12c4330865d0b520042268c4d10d672e340b58a3c89a314c4268456d8c4a392c069815b011215b41b6859d1ca624543f9456d9b161acc6698bd5189a177c2b646b398562e345de8a3d0d2f177c30644b38966334c5c68d83163112ce6008b851afe2c42119c165096608cc2f485ef0baa049434b89b90c1a258a34bc62f0cb2124c24a8b690c1a28b2336cbe3180a30542ffc4070b2512ce21d84b28ba338948d544b38a5a05942f78625176e392c17081250baa17a411984b302b61744345829b03fa168c1b58e250bfe229430688448967392c0b28dbb0d6e14b42f78625176e0b8469f8c610b460dac72384b30d1a389445b8df48c7706cc18545ff824a392c0b2852d0bde18945db82330bd21754170815b0ba21a2c14d81fd0b460dac71285350fe517462e885ff12c6334c4ab45ff8bfe26e4306c27722be196c24a86388bff376c66989e88ba325542e88c15170e18b411c45d19bb618bc5c1823984ee196a119c43b02ca17bc11984a10bd21754092856d047201942ff82ef120d08ce21d823289a313443518879121a1be2268c91f165908ce09281650bd236ec35f82330bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431486e86f721bd183641f90591dbe08c47f945b1811616c2304d1350dee44e22ffc2eb14bd17ae135861685830b0494d433d80520cf22d8c341005d16a621485750682168a2c9c603044515ee906809c800f15cc003456f8a7e14d4611456d84da085a2adcb6705d62cd229dc2ed062914e61d58ea48a1f433487d86f721fd142625b84af180512c60b7851a839b073425844ff85da2b1a27dc2ed15a513d601a806e89a326544d282eb1371132e265935b13010e2e1c590f4800f001c30b44cb85de0bc44cb44b1968e0bc4574443985da1bf21c5d0f90dee432a1a5c0a91a3d0c0614f834485332cec1788adc839b0bbc1768ad481af14ac64340d58a061b0a034c1c718ad019e296819c803b149c28c40078c4615cc00e859f03f2167402b861b0682001c04582e70d261b34033852700d21bbc38380d50a4e15cc34986cd0d5221b4347802f022e146a06ac6230ae6186c00e859d0b3e015c0fc80670a4e0d0403480d680cf0d0424284fb08450076311801d000e15cc311861b090a166403389350b7a008436686930c460b9c38386ef0a5a15cc30d8527084600ac0fc834d0531019e2b986230c36121432681fb03f2001c2b986230c36121404580d504d6019c2938421005e066e0b981cc80cf0b9c311824b095a15cc30d840500421b34211802b069a07e42ea8693053e1a3c34a80670d6e066c120406783da019c35889ed141a10e44c98d7f13ed019e4b9897112fa156c4b740078c4600740338006839b130428d411d85da259a033c4ad04d60734144401d85ce0934123809f0015001e01086cd0c460b9c2958c870ae6186c242808b03da07e40fd80070b3a0d042118069023a019c321801d0d2a0d2c1808439112a2cd41c58ad4887318f45a3434b8696299c53d8ac307170bb4189434b871625ba034c485011619fc260802f01aa21b4326406785ce188c13a824b011a15cc30d84850452008429586cd190e07e40fd80070b3a0d042118351057a07b404584050bfa04742d386432452007434a806900ce195c180843f13a90c0644a838b130d01a615e822900ce195c21c896c80cf40dc3cc906680b329441788a60803b21b40df4007890a022c2b980590842007433f84c1005e019c03480d5000e19342f588ad22ca22c200ec421090a022c2b986930d9a047432185bd0d1e0a7c00e81be823b14ac06bc4850116193406a802f02e6146a02cc4850ae61a4c366842300560d3414f868f0b7a1aaa010c2e7023a0d2c2b986230c2e186c24284ff08460d042ce80210962016404584cb060224d42f5850501ad0c06173864d18ce032418084aa81af0b9c15e89ed141a035c27a824a81af0b9c0c984ab18ce17ac06b853f21f5132e1a580590d2615cc31186170c36121427f842306820b9c36686ef0e0e24d48bf8c670996092a1a5c4ff0962188c2b9861b0c2e121421182e70a561b3464380210116101431584d10956056c4f68dd50696306a27fc0590ae6188c30b84fb895a13d613592f0896315cc31186170c3612140458423004212c427a826b037d13d62b986230c2e186c242842305ce12c4010808b0496132c268c271037d132e0c584aa8963188c2b9861b0c2e1214211802109620b9c04f80fd049512c602c85730c46185c30d848501161ab417386930e0e0e4418084ab04e218ea180c2e702da064c06f826b0495016626883010d2612c42b986230c36185c242849f05ce022c202862b0d9a0164211802105fe12ac0ad816d01be09f412581931926132c272c4b70a29132e6118c33064314d43da43018d2612c42b986230c36185c242849f06421a0404582e7015214b445d84ad08360934712917f10da17ac2cc84a908c9016602c85730c46186c30b848508460d042ce869b0baa1aba17fc2ff0601016634984b10ae6188c30d8617090a127c190808b09a2132c45d841b00b23892268c2e70239132e2b986230c36185c2428423068216742ea8b6e8963188c366852b10110c8604582e705b20b4c0b6817505fe037c01084231b760c84256449f85ce027c13f824a891b0324063830a88b309a4185439b8d521c0427f85ed0d850e161778c7286e7072c007431795ae0c4a167c57b08b10926278848c837b0a3c351866e8123094c0de400f8492024400789f0849302441248ab3164234b452242cd85d24b22124c0910876092413c8565154e2c54350828f0cde12bc5fe42498492292213cc62f1ba909265928d2d156d08ce31784ca843b07cc4b1416589d246d2048c1c901210496332851081230494007843b0122056c0b29303001e14d46f28c2682cb4c0c61441258122056c21d8165024a4c0c29a88790d421be43178b18824b14d4981812482cb02440ad843b02ca4c0c520416582ca4c0c557416583e622549818b1c824b37945c64091801e0244092853502ca1a846f486fd05de2ca20b2c5351bca2e6a092cb9d02d6292a048c2e11aee4b04170843b024a35dc18a8aeb171e02445d1412585c229f450e82771aee0c5a08ec175070a16c2069c499093d03160348248815f139c8da40918aca0a3c25b821c807709bc0f5400f8876003a008c2771355003e008803b156600ec00780910bde004471d839b00222b0453c887914b900ee008803b154e00ec0088aaf0c5e296429a88a88077024400880af0076392c007862506da) (ReplayFast.packedGroup 6 0x18123dec1950f791f8671c8e050b6e35a23ebc05706f91efe0718cce8f7b013409747b780a21a4c3db47bb80aa04ba3dbc34114251c5634980170e291e3e348878f13b613b44fb478f8d2213a427889e28dd7277427689fe8d5f135c2678cfa8c1b33c44e98dfe8bcb121c2da45a58b4a16b42d78e068b4b35b42d58d568b0b111c68244ff8d220af46e2443780a227a2205c5010d850c7616c81b705a50c3617682ef15990b6e17784fe856b2c4c5a982eb170d0a1e4b48d651361087e1d983a71d3d082607c81fd809601ea0cbc3bd2281033600b802d06f5006e1e8859c8003000400d8d0680471614337401b8f1e065c51a801b0002033c06185d50bba1fac20381fd04120a1c3c78a35085a0dcc06680010bba175401188d310f6211c3eb40238a0e008a066c821109e09dc3df4023819e033401180890d320c2c6a382db0dd60a3468786b484130344067830d147e1a0434582e90c9636cc43f886712220ad410485ca83fb006c0cb87eb019e030c3f6828503fa087c3f041fd8f1e101c04591690ca6416a0cbc01b0002004c01285d50bca17743fc81fd0c4a169435a836d1155006e00d860d0c4e28d43c780cf0186021c144831d04962f3c3e382e706a21fe44088407086e004c011812f0116195c3fe87bb0fce048c798401b8c1a189c2ea831d032e1f1c06880cf019a006c06183d308161ef20cbc627010e0b8c12586af0f8e1a4c06780cd0046004c01287b724521ef41eb8135032d1ef606880cf011624fc2e6419782b2065c09746af85c6022435787bc8f7f022c043886110b21efc20380951ddd183630687f48fd728d4408478f900233d40008cd509da13c4468460d8bca000218ec78f00010c3616e8c76860718a48b742c9a452172a14bc6810d16172214ac93f0c3108162ea83b91aa1000640b8001019e03342ea8205052a1fb4185808905b612ac34086e102aa1b0a14ac7eb052a0a5c0f682a10fcd0a5e0678001019a0afc18187f10fd60bac06182890c1a21c2102c0cd019e000404485d5061608143628681052e0b6c06680cf06161fc43f5881d0fda20041758904840b034406780c30116021c04486dd0dbe1b84380893f09560a2430c851d0496030c06782890fe220743f688e30fc100062ea82050f7a0b240004205819a033c2ea8089147e0c34340831d040923e60438013004a091447c8202948718945db836d0d5523e6043862714851836043860c91c70bb413b8ac5213223e429888e294870b7c12545c380c2039c2e14a3f811228fa520c2df095528fe16e84aa947b0a24122456b8c4a15aa14fc02d00560a7a51dc6250b39250e4a288a1128528e616f8269235606dc06f4a35811604ea149c2df0eba093407980ac823f0a4c08f82a294431a4c5104a2d991228b47114a31890a319a19bd309066d285e1d983bf142d28be0918920942f285c7024a2d87663812515c0eb01d23682514cde10b95083e0ec820e8f5f015c3d7837a944f36044f84a21847607fa50fc66b054128764aa86931acd286634986910bf5241e22380f5120d285e6f8805713d128560ec820d84aa0832509c44906f927661ff840113b22846228831093eb0f441ed8df08de303ac37849eb80962b9a4f4c69315cd2786091892693b303d4077840093a7135c2698e00939715e430b49c9a06e3e2c15790d0934b189c2cf460b883a182a00fc02d004a007c00b82e109e5159e291852b02f10d5e37486ed049500362bd834101390016118800d000a1d5c94287130cda07dc2b383570b11169631285a492e32e845a182f115c9000e23c800292cf038c037495988fe0e824abc531024a1be2229c64b08a6193248cc01900f5243e48789ff0bae281248ac9ff1af625ea487c5e10bba27ea205c40b01bd24362838178920f11f4252490182f61c7a47ec3d125dd23ee19a8471072523d623e8dfc91e7020c0408ec88403096c1004301805a00ac18048ef8092080c0fe86270b39239e07d83f50952184c250847d08c523962b885e90b3d235e24183470b69233613582a922fd1f3e30f87ce906311ec31f42b980ba017c15c420190620802465c5230a3523261379356917709bc65748b78dba24d23e5c2e90f9522c62108518915b171c1ff48a981da11b48ee48a580ae16c23b3c4470ecd22762db85ad21d11c2e12a870a913306bc04480ff248d05de0d78176911f4c5c3c8487580b6476a438c087048a1f820a7c42f029d21b62da802d0431059e1e1843302cd04a601a812890bf40cc15790cc902703a403748038af21eb23f9c7f31006204a421d0e50b5e40ca401c8431005217686985b7218d214617082d49093057c98148478246337240cc5fd0c911fce40188190fe521161d69130903314d440c483fa05a137c81a483b9cbe16dc73e40b9806e326405c483983da091a3e0c2df05a51ed66b787ad8c46185a3d5c5291191019e05480668f1b18a445d475d85be20ea336c0e51071066e293819a88bf189c336424381ea090a22ec45f0dd21172378c3bf007201ba35fc27f04fa037a359c53123711abe18d84aa8d5b17ac14246ab810e022c2314539904e3a6c29c8eba8d3f19fc340811a8d330b8406680cf06162cc234bc429013919b62bb81f90b3d19960b9812b033d156e2ad8ba485831ccc16087288cbb25bc4b5835912d918ee37b90028c6f)) (q (ReplayFast.packedGroup 6 0x217e0548629049d1fa6173862701ad1f8e26f8f7883471fa40d18cdd0fc5211642f8f868c8b1aa436342978c5a1962090c59b1f25015602a8120843f087c75b8845228900ee34586810d0e1a342e7803b052d087e322821f1d5128ce1b68a3a897b17bc25e85ef144f1b0c33e85a0938b13c42768a32912f289c4b940898112225a4ccc5431b89207640e80171331150e4e285e10a85271629e89c4933348a406e91a4923b487c04e43d787ae471a0cbc3ab032d1f3e89b9149074e4542031c1e30092018c4cc469f8c5e2fea2e1c277123904ce26b81328b37166c26f84d32221166e88984d72239018e031879c831b18d44884063831a018a25fc06108f2499a0c6c79d009206321d1c4c1097e00ba0d0d0ff0caa4232031c06303c60124101857111dd063e3448a8e831b078c909406380c61e72085c1b303a9018e0f18419027e078c1f78063245209bc12880dd239a4b640858001009218141618ab507ae1f3c55b83ef0b2a17245cf836d0b3600342d3818d0342194432b90b7213a170c779418d82561a7c0e5818d031e07241d145c3a15e3df404283350352170a55bc46b08de11a489f4ab587de05440f1810b23864b64914826f21f2194c845414592c209dc4db410ba3862ad40858faf2386051487b410b82164b640a890910caa44123e7c34106da1f3c2124ab587da0f5c55a815121d12ad626b815121f91066024820283bf077c06e8418953317bc54c411182221cfa559ca45090a1eb2558c04f04052abe0ee825b0445266e31189718b02185a4a0c2df159524de040899a8e170ecc385473b82021cec240897100150aae155893712812ab629f8c3685bb0b741694999933201ea10ec21d12f92276882889d206d17462e8830495570c148654aa98106094c9354419820212a20fac41903e92a9e041807f1dc52a9626784d31f1d2a8e340868b0b952a86054862919652a7603685d2953717ac0ef4a9986da089254bc2db169d239e8e188e6952b03dc2a04a93890a108a4a2c6ed0dc211fc2af493d8c5e19623bec45f0ef9006e1ed801a871f015c1c742ab855624de49e893712892a468d987ba926f0bc449b42ad81c60ab2534c3a500dd17fe2ff8a68951f046c167493d85da0bac49e47f1a196420c32a90d284bb098412e90208fdb1fb43f84a8d822a06e2545c4310f7d2a2617891b88d4f1a843538b348adf15bc61948298d6220a210fc3b1043d205e1e5881694f319d453c48098a522022324c5c70c91204607c88108583483c1604a87810e48da4b3c03312cd1d9e23e87668f571c043d5404d832a0132112c61f044923ce03f88f2836b06d48f14a858d9a19ec34180650b9e121c36791b124ae0272508c0f514212a0e074830895032f0429a8bba94ff1d54977846094f703c4188432381e20c8a3fec0532375026e23e809a8e271c4c3fe83b7075e0ea474c47138e2629ec1e183bb1d4529ee89083c91d291c4e3899122844f089c8714a798cfa1a2c3418a5c94e70fd41f787fa84db09b49ab4829801e18a44144a718b0617ca537c6350cb129ae3548b9f10aa042c35a4a4b88063164200451185e24b020afc15f0a21202e31483908eaf1a4c405471394964502386c5ed1b510f3e24a83ce883318bc31a8c4a83eb313c3168c50823f1494312841906d6118a002c1d900be08c401e807f0eae001494287130e1a0ce408f81f491c7020c951420183ba08022cbc5970be91ac631088288d3b1a7435846638c3e238a2b0ca1f0b15138e2b086631a26185a251c5c1119111d623a84a286b7138c1ad89ce80db01b48d249c1805200b4731856b06f50d6e1ad84e306b22702271c4e306b51176232852523ce117246fc2eb05e22dc21b2c58700e6237c1b24129820e04a2533c47318dd298606d8ca494bf1674112857519650136078804d01592976036839e9067186c1268485106529662b78c408c8f191c2eb85df1381191e4e185e313f51226323848891d3188447448098ce219ec4044a578c460b7c1264a5389261962528c47d088e32aa527c535183d293675c8ebd0dee3a4a525c7fd077e3a92252c6290949144e20385129493189c2d14a4786a210140334a458c46186a51fc41d043528d63108629001d0d2e314834a942709c46474a0b8892361a251c33318d51226251848893d3019432684850c35105e20b89d38c420b1a4ccc0c9245125c625288d109522026314880892334b6412647538c061e620fbc1f70ea61c8a488c62d141524162d387b0818b09ac062420f841e216601b885890c303ec43048f588d60e9c5aa48e38ae6168a433c0ff0902219a1bcc33f06f1234e314828491a3129429484a891570ee45a5460187b618022c9c25f0b2521fe074935290f70f2c075846d10e921c61ec875490cf0fc499c41b9837204d238bc0fd0e2d192613784870c9121861ee891922e5053e199814e90b347d4037484f810609749354821868a315240bc037102d20768d280cb00f5205e075806e9023351403d400381da098c1d980029003110447a437987aa0de23fec7fd1d360ecc89647fd874e0eb475947f985da26623fac97116c60bac59747f196562e741758b5e8fdb1fb457182f116811fb617782ed159d156e4b882ef05da2b420e6c1cd0ab51fae57082f1167d0c7616f831c8963149c25847e798e21edc63c46058d26) (ReplayFast.packedGroup 6 0x2a5a5b8c4ed13c916e648f84cf0b712dbe710806886df00641b74adf8d9e2b7a1d1cd0107451cee159873a8e1711ac3854365878a0d920b3c0f302cd2db6147829112fd2da65228ab308452d9e31187ad063a20dc59a4b638c561ed25afc5fb1b891fe62f0895a85cb0b943fc4b5d8b460fbc2cf45a98b520272419c2df10650cde19b82ac96ab184c0bf824496a71bb412742938526014452b4b5182b206c409a4b3981ee07f2592c3eb0a0922b62e088ac947b021c06180cf14792b6e93a8aae812b24b44ea809512c12b2646b85e50c310a2e027828a831f1a2c0c74aa1986a304246cc35f11b110a621489f709d2278a3f5c52d15410c3631a823880073c647788e411e2a3c240018eda85d70bac18687ea952f0b4c18581b785a606dc8d5421781ba085a34fc69f17ed01c62c08070949f293c17882ef1671293e56482ed15b524265708bca91c3337c231407180e22cba437c0dd194d1f3e3e7862f12111fe6367886e883715fc20d42eb96ba2e641758b248c1f0324065864c80e30194038860f019e2a5a3e7c8e118311b5652786d4832f065c6b987f922620ebc89341978f9e065c89683b122451fe61dd83a922890ad61a3861a85330ad43fc8298873b0e741bf8618969f07d48814b4ba60230a2589c6350df52a5e2bf8b2f2346193220dc41b043529663168b12949f293c2978c2c8dab293c61d456f94b214bc2b7400d8dae1b3c36a86cd013a003454b4b2b883604ea476cf8521960abc818482784ce07aa1e0cb4b16560f341e083c71d3114e629c88271a1a23b2416c82d0c352d2e5958b4b07860eec75b4b4b9d3e0f248984b4780560dea5a1c495092227324dfcb43137d2cae5958b47077a0efc75d4b479d660f148a84b3b8a5a0dd258ccb19167518c63aa8c830c612d0e29a89c6966f2cdc72f4af9843e1d22322c7030c891c163828af896832d042d685af21d52d0681685ab20712cfe00c839e967743946858e82966f40b41d99030966b27a430b46ad81fa1ab2599cb2f22fe27a42bf91a2965f185c30c808b00e12cae89b912d07963a6a590d1b713bd2c768678f89055e40d254bc46519552a0613892a4843f2a5c540852f178d0816102821e9637399c75086031d2d23b64138cc891831d1439a83a70e81089e11388c111da3a0258ccb191d020ebc73e4b19876e340a57ccaf921b5230646083a71cf52bf62748c0e95f33a0c1d690e495ef05cc0174af1891e2dba535c08719cd297e2cc87fa8d630fc42fd434b8ff616c41a5403f81c600fa353c52d0d611a6e34d86a68fb700943ed45dd874a17722b5c56b147315d457c48339066185a50bc05b245d0d9601b836488171c042054167810e28e201fc03f02cd27062f48a6a9253189452f47db802e27022eec3cb142d0a4e3118292800f188c00344f3966213ca0d1c67f034513c689690a50caa44e2247c4f1091e261a278cb19039613c22e1c6dd0dc2091a145c23b0515057e25b853f02bd0046008895489e32bdc2788af10bba24ac423898e89e31f6c2b884f10baa24a444a81ed096a26941a881d315fa345c49185c306312bf64aa816b135524a63ed85d512422bf44c347db8bc227744948847131913c666a84f10fb62c6621491608fb724843ed898695fb36bc57e8d1689e313c44b947db82461f6a589c62f188d2c4617d88fa955b420c32990d295471a3434081eb15451fd629a8aac872f1004201839706f9156e2ad87f4807719e401d4b0b89da301a527c53f149d2c26682880107fd2c165be82eb16a1134626584d095d72bac123482f81e2092a102c205105e3a541de8ea296070bbc4e34afd83da0d4425a4afb98e625323abc2e70ead2be61b58a3a90ab15c442a833f1b992bde247896e858700b4161477d8c4e1df2578c5dd13bd0b0e0158019238a189c1614aed81920374253441381fe129a160c2c101390b0e00085d50586104c2ce442989da10a2575cd2304952ba62978c3a95cb2a540ac4ae18196036c0ea4aad955a30724f0c9e113b50b065a282c095bf1464372868e885313c44ed436f88520dbc0538cb295bb091c558824a95b3015c1fe4ad7824613223dac2df0f69294e3178a528d670bc43594a978a7e2a02011c0230c79237e29886fc906f190432180de85b70b6c56c82db11be2cda163c641106e120c16342db952e0bac16d8af695ab092c8d08ab0817b032405e4ad38192462a55dcabb15a610c42178ef495a7435c21a8ef89237246c21784351c792aee77d90ed0866436254ec2e715750ac61588246853f0a7c03641a38d121a3454e4089834602220c7c1a3031d1ff60d187fc8ba3068c2e8477d83461df24e0c1a313810b3e0d182ce95a3068c924482183462082452c1a31149284e0d18a129473068c51c44138346104a279c1a309e51afe0d186be9133068c44c4069834601a22d8c1a30b610bfe0d182fe81a7068c0694acf834638922b5c1a30ad50b0e0d182c2900f068c403434983460d220dfc1a3037d037e0d180de805f068c0174acd9e863d1c26f8f1a958b33744c14ac3912a07b43f9827506311ac640586b106e52b063148c92957f07cc2b04abb8c5202a41264ab7880e193a458c5f90d1228fa1d1c1a3074622c40174071834601c255ac6230ddd2a3e312919490bf04046f0459b8b363e523f9c2e710bd068e0d181cb0fe5))) (q (q (ReplayFast.packedGroup 6 0x2f3c2f78af100ca07346484117884e018c3a5406781b6019c01581b30af5019e31386d70b321aac1b180670d9e1b340d9809d14a2070c04e83470d9e1b3408b8af1001a2f3c2f78b4e822f1b3c0aa81510e260fec57c406781b2166436c86d70c4e092c232874d230610aa003c0670392001a033c1c9015214b417386270376019c44587fb1a3e2e8c1b58117033e2a740fc836302e216f406e8119a5e212b208bc62700ce1fec1b5852d174604ac2e8406783960464033811f00ce072c08c81170ad504662968a42822f019c33281bb039202a429682e70c4e1a4c095819f022605c408c8173022e09345c687eb22e202741b685950de61a3c39686b915c9199603381cb015214b4173872d0cca05240cf852d148602a43138a9d11ce470c1b1817312511cb60e5852d1486072405482e70296067c54e836302e61fac1b681df095919960338665039614b452180a905ce15ac095819f02e6044c3f5815906da1412332c1cb0a5a290c033811f953a02a429682e70b320d8c33287ea80cf071c0dd81cb039202a429681810c4e08a40138a3906d615d408f8067149246c423e874d11c21cb41d28bcf095a378400582bd15e228143ad883b0f3e3bdc2db8ed48eb73a243cf8efe8e5b17bc5e58a5f153917461b18a9c8b7b0c1c08f8af68b3717ac57544238c461f043458b3486570aec38642db93e20b6c4f88535030a273c6f483211b1e27f431589fb13a6101420e915b13cd0b6e27489dc85a311041ba407580ea20da00ac015027e108c38080150abe1b2c38086c70b7a183c2a0867d0a5214ac374875a802b108c3968b1908461b2c38086c70b7a157c376852b0a52148c396868100ca0cac00a82d122fe074c135886f152e166a00ac1b1179a04d40e98015005646cc8d585d10e260b6c86790c7099e4332168c4230d961c0436385bd0cfa157c294852b0dd20b443adc5f51522168a168c70108461b2c396855f0a521d6c38982d08eb716641ba42d188461c0436386810e5a157c376875b05a2048416982da8eb706cc13881d306151ca64b58983137a211c49244238e02157c37486ed0a5614a429181510e5a1ca44e087f70eb601942b980dd027620b4211882f238a198a3adc7010abe1ba439681510e5227045c480648e5b1c045bc86c30d52320a394c72d062a1ca2396c7010abe14a41ba87130e3e1ca6380855f0a520dd438981d3134d1c7e58189828b63170445d459b85b604862cd812089bb17ec4cc40978106025a25fcbf3123e2fea132c931143502de0ff89151a81003600c800d085612fc00c800d0d9a1b44015802d04ca02dc0328a85150216fc04e87410b621cd446083a910ce1d1a05bc265097e006400686cf0d0619ec366802b005a13745a2875b236216c43ac85d311821cd41d580b689bb00640068265097e1b443998b2b0e961b3c341867b0d9a0064015802d080a46c42d887590ba6230439a8653016f0ea419d80b70e8d099625f8019001a1b3c366802b005a1d8c91592290e621ccc1328711013a036406e826f251a10148d885b1237e32ac3a5875911821cd438f842d00c211e448381a516b61ca225fc019001a0cbc015802d14e2137410c84a30ec648ac91485c50e624dcc2d3874b0e66247406c874101064a348df84bf23021c7a26ec42b0d9a1b44015872f16722a0426e87110e6246fc38f82c502822b1c157872c967310ac341867b0d9a1b443a586390ba60d1c595d1e5013929c6341867b0d9a0cec5388a850e96172c31c4a718ec648a4399826f0ca61d2a006c6d10c2601ec06580fb239e0032286c7010a1928fe3548dd8906715cc3c682df0f5a291459584f3159e28c45ac8b728d8b1aa436242938c4e15cc0108663106628fc14940b18ae217a43548dcd0162037413791a5173d1e0617f8b688e572ce44d8416181ee05821b1c1fb03f200ba105c435074e1cac3c09265066223d41b185a714e100160ec800504aa082a5d5c1d9000a08325d4c6e10dba09341414ba78bd226925d2c05700a209325d1c0870116118229ccaf10add08861e082210a712e86182809c853f0a7c8d24b798b7e320a554c0e5155111a6234842f0f412d2e3bd844e95ff2fc457f82ef16f11fd63fa8b4a954b42fc099c1331ef6133c7ba459b954a166a154c0dd05512e763d88244968f00545a34b9b80b6018473e4b9988f611e48734b9596ca43925c9c4810c992e3e30f8b88969f01942b78b4e84b7017c12d4b8da5fe092a362c5e90d892ce613b895a84b7077412d88e295232a4459c456b88be00bc0fd856a8aef189c2bb81f90b4520be4178aea8cbf1b3c2928ac0887f10fc118865e971713ac56b4b898ae62cd2474c57311d11bce29686f2970f18d46244b838b621182599c5eb166528de09189e2926328dc0918930948f1f7452386069703131c334858891c323842504a7f92f207cc4af44638eaa29fc23142a583e60a925bfc8370b952df63178978965f2cbc30d848514252ce659c8158956b1b3455a4b7b8f521cfa45ec013004e0dec35540a58a5a029445e458ba612259a1d1c52703360e8a152c2a50b15127e2bc849e860f325c18348f199021e7c65a449f906e1cf217fc02d11e1059e24f82fe814f0b7c3ae8a570836021c0538acf09e621bc0b34b77a62e2aba5bac0a706f52d663e08ab316b20bfa5b9c8030c86) (ReplayFast.packedGroup 6 0x1cda070c47f0de902660838fbe80bb046c061805d1daa026423e8447084902660ce902b0116030c81880991cbe016c07586f10e36039c816848301c2037c04481b3206a3efc814846d04ba24da070c11b20620264073902d0eaa0f7c0a18f6b033a40ac72f86f1252e40c472f80eb00b6044c81481a901c2213c8104113a06e40c4138811681cf044c08d409982a6046a02ec19d0236054c02e83a50eaa176a02ec41502360674793805d1f7e060c0a98e5f2056010404c842d02d1017608d81431ed640d402e81a510e2046a02ec11b02863dac81a81ab082a3c9c02e807f033a40ac02080c32062039c26f846d205a120c3aa8089074a0f84128922d08690676234811b851640d40e28ed52066101408d82b3206206c40ce42fd95e213f2159ce5f01d6046a0e2c4050516071481a428ba06604fc17e4281a05a0cec81941c59cbe038c08d41b1a066105479384470b0a1d541e883db07ba40ac81b82251cbe1314074902505163fb42c389dc823740cc817808b082a3c9c72f803500b6030c08d90310792152c236806f0e361c943bf877709a6125c7b5842d06ce0a0481584c5099e40b468282b311ae17f420185a70b7e06c481c80df04a220c42a281c5119e1e1a1b3d02f09060672140d033023603143aa819c818b40cc81884d31ed606c40ce80c5084d046e8198e5f018611f41b384a7082a3c9c01a80c31a9a353c2168447088611042228ed520560f0c04c818103063efc4398281023640921b3c48b206610547938e5f006a15241bb842d093a111c2208ed520560f0c262806f0f7e1c7439081d30ea21db45b5836709fa09dc2f0866086ef11f4819808b0186134c7b584cf205a34148be834711ae15e459e8377038620da234c469205a044e81a84df022511a61e9875482d310547938fbf0306397c07180c3205605a40949031206611f4212c559094d0dde46585b50c0219fc2e541c5838a0cfc8188425234a036c1bb80c5206d0dde0e29031067e10943aa902f08d2372481c91c7234a03740618d4d1a9e1954812837709c20dd409d8af10bd21a7a270c52911a6118a1bbc33f00a2316c1bb852905020a22234c42d08620ddc0288ed4884b40c41ea83d3206e1094062c0010186195c3289025018a40e2212d033206a134c0d88f6a838b1524818902b084a11a40a98e5f03c240bc3aa83df206e40c432b81c5204911a6212902b0a9240c481a846d08d2054c72f446981861bc40f08725205e1ddc045875511ae1e841ef842d206e15ac68241e18de207842344425884a13822b5c651106e40e2212c13f205640c42a48e5f0de20acc39284030eee11a481783470906235c2df903908de19540e987a1204a10b41418803084907160e292f289ef11fc96a409992ce038c04c44e1a0660bf617e8f6a886b01cc72f442787aa40da20ac14d206a40cc09b84d31ed50cee267903485fb134c81a42b38de21c943bb84690eaa40ba0fcc6f1085e0ccc461871c834b137c816419d899e40b20bdc25d10f5045e32890388227050c7b540e188da40d2061c0c301fe40c424980c70192032c1a48ed501fa409408b80c70192032c1a48ed501ee397c0bd87be818740d4061902d01e23b5407b80e1033a40ba070c0f71cbe00cc07f903108da05ec3ca80fd204a03dc72f80ff206211b40bd80cb085a10d48159021068210942fe811301c21d92089c22d04a601841118b5703ae3fb445280e11552069c0d58fbf02263daa070d29712cd030e06180e101fa4092070c2532041030e06180f11da9030e07f9031206a11b40bd80e1019601fc0618f6b00ba06ac3c38793092e10d481584d3064a40ca061c0ff206240d4236817b0196032406180f70e2e397c81280330f2a10d481586550cae40e41bc9036833b397c01980ff206211b40bd84310f2905ee07f903101960e940bd903307760ebc8158b65205905ee07f9031019605ec0ce9037077a06920cec17b074a2de40bd80cb207206740d2c3252055067607f9031077e397c07c8655204905ee07f80f7166d047e2cc87ae82371efc08bc22d2041043666d8cd90ddd03062b28a4681671a941778b1281431b04854409d8aee117c2f78e6281231aa436140678d06001c3138067147226942ce836d01224b9422886130e661d1432b833a81231b6404882090495024636786830cf61b3419d82c1080a46c422091e70eb21d1424283b10b9218e43a540678d061e3436c86cf0d9a001c3138067049a02cc17e8a0b0219019e36c86d70d9e1a0c33d86cd000e189c2cc86ab00ce0244125819d08ca0acc8d8847d02021d343a5874101be217c480873104d21cbc2e987110b6e0b143c440918b32001c216822901221ce43a6809d0e6a240439887430e924ad490f833314ce081c39787910c062dda048c0a1000e4b9431386d70b321aac36c822908b6030408b80910c2605445e787d1065a047a048c6cf0d9a46c4930840512021cc439987450eb248cc397874b08d607742428a130e220b140d280908183001c97280670182018c0fc40c18c561b3c36686d70b32189c22d91b10142001c97286830cf61b442e992cb023607e40a88613018217bc3e7830503ea074c11984f71b81046e36b862708b618ac050800725ca1aac0bd86870d0a09cc06f841506c6046c0fcc4e10e65046e09f81490235047e36686d10c26)) (q (ReplayFast.packedGroup 6 0x85c023827105c605ec3d34271808e18d4381918f0baa1b1c34a87cb0df5090e16d8a00842f090c66e419d873e0e840168216824f1914023819d06ce090c54a8126833b0d9c3828959190618c447f827121be0eec87c41278cc609c403290df1e7e43fc1e181491d11011e322848313e60cb4381918f0c8a090c241819d054a17bc02386c70d022bcc96082e905e20b745a6404798762f44277849521e63cec4ac8705008e049a152c70308d2090c322918f092e175415289fa892f120c32289f3140e263c28887030d8e191424189f3140e257429a898f0cfa1a044cf84971c06280a24bcab30f5a319c3e0419d833a11a4381918f0baa191424b85ef12ba0d4443189fa892f120c32289f308d2090c562832d8c8a109c503419d85c6120c38186c70cf61914348832d033a125c25a880f15820c0c3148457026e1eec3d4824f063e27cc4ef898f09d2211225ac1c90f49125e0ce8703231e058424b816316a1125e24182430c8a197c24b419d8e06463c32283510bde0672252c49506cd125e36a8f3c8907073c23482430e06463c32284830bde125c2578cdd12762e2c579448388d2090c3228483092f3374587448388d2090c381918f0baa1b1c3228483039e24ac68c82a513a220244ae448388d2090c3228cdd164d11a62348645153d11a63228abd03a636544b9424388d219144bb84690c8a072424181d30485120e32284690392120c4a581231829090e1218948890714d424184e921f5120e32289df08d311a44f2863508d2074c19089da865b09b43d8832c88d3120c0918469039224ba241c97d08d3074c2348d8f12e511a609181c91b1e249a22acd8f13b5113e006857a844f089c1b3432b92a609dc4d442bf943e1632124c63d1339057e29a84cd1bd20924227815f1b2a3002124c5350d421be4317844f04920afc6ca8c16857f0cac29a86a10df218bc37e82ed089e0afc4bc8d95170a197c53f863c8657113c1958de9181e2bf42578ad712f1113e2278455057e15e4190862b0e7911566c7815f1b2a2ffa227c8b1057d0cae15f832b08aa11a46c783210a0e2f3c54c80650c5e144422744698656115415f8a99179e14d43508d8f08d21acc6ea862f165911a66ef8c2a88ab0afc1958bcf0492363c502444f962e23a4596432b8a6a113c15f92c105e214d435086f91bd218ac57a88e910922bba15fc4550a6a11a46c782bf15120cac58042bf857e14d43508a4f0df911a60c084270e5111561248d9517c1113e24a84ef0a99109e2778426888f15cc3d68b890c1e166a119c233187111161738ab486270c4c31e82751071045e08b8414888714c437f42b38ae20aca21ac52b0ead109e24a8d9a884b1b7412641a38cee068a128c70104a1105e3ce8b9c85870b0c17f44158ae22e9a208c6d10edd1036320841687c30d1c241920d0b75068e34281a287a70fbc5aa42b58afe0ad2038c57900e10dde2f484b486cf1ca40e589c706ce26fc67643678e521c7c0e489a686cb1b34367800d0d2d045e2f480b11472045c8e240678da6019a19dcd1506a212ec153433385362b72159c6a90bd221542d0428b8c9e19642178588850309dc4dc42718132244212fc2a916c1097673586c11ced094638182ea8487048c4ed421f9912087670283ad1be102462f4809083f314a440541f3a39a091a0e2c4eb21c906c653c85a2835715d42d141a98c76403a0d2cb411139067659089c282f725944a781f3131905e610e8a00818318bc0604169906e200a08dc0e916ae00dc51241178c4e24d447289c100ae4d52070c3d5238d031613b8968818702ec07080c30fb202aa05dc0ab022e225c14380c504ee030c4aa894d0cce048c0e580ba822f0a1c0628277015615244e28cd481cf014457340e1857a1cac0ff82831ff2031618c8286818702ac2f089b10e560c62055c283028a07fc48a82bd1ff1026631a862f1405025e064826b1451017681a805d2056045c04b83d10156031202ec097074a105479381691cbe00d402e871d00e5017620a8f27015640cc26281691cbe01748178333022e025c01a83a503f240c41ed903706ca3fb4061875123e60d8421684331daa348c0c0818b0132318a055c097082a3c9c0b48e5f006a045c02e902f010a030c1ec83df07a640c481b902b0de20784000871b0ef6113c3289039090e284c81a90290a6605ea04bc097015640d204bc11b2062067404b902b02d2397c06183c3267240ca055c11b2062045c0ce91a50032105479381691cbe030c6a68d4f01c213d44b380e91daa40940738243169202aa070c05d205e11cc0708117033a4694015809720560ccc38d877b081a299c2838fbf035e05e40e5821e81c3046c81881170186038208dc05d205e025c81581690236397a0cec097205605a472f811700ba40bc23f9031023740d437881e10e3614bc5a5409782d2397c08b833f11fa46946e4903101ba119c81c9035012e40cc1e4854b023619540e492f12049025e08b833f234a37248e38143022e40d447e903108ce169c7b581ab02d2397c075903900b601748178085082a3c9c81087b3012e097c94b8823261e13d43ba9253106214fc248841082d3054c145411b80ba40bc20a8f27006a03ac0f0806f20561c943bb8497085a10c453d8ed4822f045c0a18280822f20fc7b54113891e27fa073c455094a) (q (ReplayFast.packedGroup 6 0x2ae57880ab0d261a441cc841e815702ac07e8325864a09f40e080de868f1a4449643258d2619d4338869126ce268414280b7012e243a055c3a50d261a4437182a9084203e408080f303a210e46828347085a11741a883250156111c1148c890f7e32e2223c6910d2602ac44889e30452345c21488f088731b9437184610d221a4c0558229087222444f1843b088e31f47058cb10866345c3cf44478d22124c4fb443b8d22275221ccc891c46385c5458cb888430aa497986930cea19c434880df012e107e48783a288231a4429c43af8d26338435f81fe86df1a4415e869303fe0dba05bc6930d2202da1d1c69100ca07d471c43878d22243a1c2c62d170d0e0e52c8c4286df34ac1aacaf112290d4e37b8178869f17ac5654071852a0b7c01080708517159414541a9835240421a5c0e5046209ea196c08b04350c1e578897a85af2bc44f142cb8a56111215dc89513250a065a1836684bb120416b408985be2b4c57080892355084e56d8212803b007450b4249803a21d211bc01d115102e600e80b8845f0074384422d803a1e1a0f7c01d0e1d06d686c85992015061e14089628137183c032809b0c3505ce4e58a0480cf189c36680670b5105c62f7836d147619f4364416f8d8a1b74472416d96f6093a050c0a12159046657889ec81af140c02340a584ba39d204fc09f045e08c46b8409f9a4a08b46944085875e0d9a041c3a906cd0206124897280ff28dc4bd407d95e2264a03ad1010b5e439a038c833088d007657883550f7220540c380d7003a07bc3ff401d80e20074007860b0fde01d44818835070a21da03ac727070620aa038c071010601d403e8881060a21a4177906c80fb01d404180810d4210e42594075892a14d440d401d810a01fc041809f1dca0074242807c803b01d400e809f00fa0b9c47980a50232020c03f88f3036a3b04774917d09be2a9a052c0d904d62b2c183407d80ea0c1403f809f01063bac774801d1dbe1bdc481852f11d501d60dd809f010201fc0418ec900ea01f422c84ac80fb007c0b8809f003a01d403e80070a5a28d405280c9153a12b4452820304d60cb43da836e814b05c404f807505ce1a444148a3502da0d2c052842482db226403ec08500fe01f203ac075010a01fc04f807d81063b9203ac01d013e23cc0b6816f00fa01d20b7c86f195611644a0407d94ae00843da834f0f0101d615d8410803b027c040807f010600740ba8ec880e3224c11b8864803b0074003809f00fa01d4038407d810a01fc041841d1dc901d603a8081010622341c3897880eb0214041867280e30214041890b06a6245a00ec09f010201fc0418ec9096a007404080830906240a00ec2bb00e2032c0648173013e01f403a801d0842188c367852705ce1a445b7812d0746092c4cd917f0596093203ac09f010a01fc04185171dc901c631180710d12145c30d407180fa027c2938071003205bc17380750f5a188c173807f010615e4406824d04962b245538eeb198616dc76940758c4601d428c8623083e45fc12540718c4605cc0b782e700e210ec017824b133617ac03a8b34887700b41d142cb8d521ff204fc0a90102020c165843b013e11a4241889e8877240c1c188c4813f0b9c0c582cb013e028c054843b11ba125c29f8454892f027c05182e700fa125a21dc07d0876125e16c86230d160a7459784aa887702141c188b50faa22fa165c18b0a4e125c25b80a90102020c21d84b51f9202040418493118a0b2c44144b78ece147225ac08101062204259c3871099125e21d84959206227c040808309070b2c4ce44698102020c234889b11d60b2c444446981020214041855d0a2a151c4494455810222e447b851311b90b960388a4485770e0c1724169813e028c054843b02da05c43ae8169057601c45994205840a0d9a208c085010623dc339890285cb021404187de81af0b9420882e701ad104603f808308210b9603f808305ca104691a92bb19390b960c382e501ad0e36048872a85cb0b84172884d0e4e207a172c07f010608dc412838d1101061e0c38815046b140402340d7846a035a0b3cab30c46059a0c3c18705ca20542088047118e140c45384b311d51046042915c85cb061c040808509ca23720f7c4b70102021428a4187810201fc40a86910e0607bc4b989db046a0b940c387d283df115402387030d2211a411a841105ca149424187c90a0607bc3e244838a4e1f32234c04709ce08d4208852508d2120c2a788da8907020403f818688d3011c42d88570a0607bc42944558e061a4422a88871096020403f8187046a0b943e14455846e1f9214ac08b019e034414a43cf8da22e82196c0a911c21fea178cad5048d0aee01686230b020aea16dcacf05b10aee30b8a930c350a8e15182911345082e6658ccd0ddd0576105815c854b078c558427189be3e7210bc7b1048d07160649314808f0aec02341278aaa471c1e04047824e25f4023891f024e14d40e98972824f09c409380470e0619148c7821703a60a942f78983238e0e240e28454854b049c0e9827106a2011c4dd8d8f13e109c60938351008e1c0c8c782710bde26ec500427183a609c4152827103a60b6c27589da85b713bc13842a5978e13a45dc427183a6049c1a880470e06463c2ea8367079e27e2093c217132a1c0c8c782710bde049a138c217131a) (ReplayFast.packedGroup 6 0x95c0ec8e34821f00dc08081d3007a039400983ff021e372c6cb825701d237b40ecc1ad043d043e198810f017f00dc1d285a7002601cc38d878324220e4c05f84791a9217046d64073874a01ca087c331006e0e942d3869101d201bc38d8783099e0e4c23c84d50df22dc450640e5874a169c0098e2f190236946ff83e7006e03a46f5806f06621c6c3c19211072611e471885c11ac602fe0ec80be807b074c01186930d220d9c124803d0bf638ba01ec36700261a4c1428c6518da31d412b8061075231c41ba844108a210b463c8c5308e200f40728231021e06b4642428586ce004c34983c3076e378c6cc837508a210b46548231066d092662e8d31076e34ea0e9c02303a61a4c34883db0bf5074e6448e2f039a27d43c78d41006e004c6d580e9074a01bc390876d0dca1b9c36d86e30a92074c08684c505f9074e09b81d2839b11fc1b38b650399040608085590046061471a8ddd035a32246a08037002636ac12b80e91c5e087c7029177039a0a14032821d843a363210fc3b708ee092210ec5fd02350406011810109422bb41d28b93030a0a12080c02300261a4c37386910dc6087412780f508a21d9c080828906ce12a42f8847f043d0a2603280230d261a441d285f3050b004c6448dab1a82377471a8e3901d200dc12b827f835a11ec124421d8d2619d434886e3043a186c20d844104fe0d9c2f8839d043d09fe33a86e3043a186c3b3842d0046004c1d28185191236ac6a08cb904fb162c336423f802603a40718c9e843b008c349869100ca17cc3498d411bba38e41a98e34830b1a4c34885f281bf0614638804318b9008e06f8022841716943f041018cea1b8c30d40238202008c0f686930d22224415e81c9091e278c6d7834684131a4c1c341318b4e243a080c1010262008c1ed83d91c5e05040e9ccff09a638d2098c0230262074c0a08cfe83c32b740ff41d39c0a137c71a413182020fc40f0869303fe008c09880130cea19c433c86e70d221b8c33b82bd03a6092c306876715be104426b8e2a83c3008c08083f1028233e43578cf0838332040bbc4cf190904061b38a1902ee1a4c23f82ff234903ce349834108820df2011c0231b6a037e02b80130d261b9c37181ff05fe0df4228824a804707b400986930d22364c6348039004637142fd85f307b60e942d38db701be0174409871b242233ac6ba40df8026364c07485b11b8e01ae23c823e80471a4434988910d22123c15d401381be004c34986910bf6004c011806b10223222011c06b002619d43388023020237346448019230d008e079806b00261a4c3488c830bee381464486130e9e008c240917e81e701ac00983670d261a4407985f70912322407c820900f637c400c839f1c0a0ea471781571b8903ce080806b00261a4c33a86710d22172c6a580f30a863222079c0f900f6006440e406b81e6004c0358a190d220d9c47e81cd038204162ac850480d7004c07987550dca1b8c035810508c501ae080801301e61d5403583670d261a441ba83c10a0a15242a18e171c4607846f8414d8bf6388a079c013143201ac079801306ce1a4c0a68375085a082c5168451066e32e2105c69300260dd421680f306ce0f2c1dc8dfb08a20cdc654414d80d6053410e41cd879a0f0c6f841c19bd60f147174185807200dc6974177843e05360a68d3918e905361d583b918e1041621b845a81e703cc080c013143103ce11480df016f2bc405b40df8026012e34986910a85008e1b386e50d261b8c7118c89074e37c41ba8b470fb6012c5c140138046004c012808705f2331a055cb0b1541008e01192f104d219e43738691057a36c41698af10399008e1938023017202ac63440b9827e0f8c1fb8ce91b6e135c6df40ab83920c7c19383a50dca1a4c33c86e70db61b8c0558d2b144207fc3d482dd0e7e328c114817704161e7c0c18d088157074c1938023074a1b9437386db0d221b8c3c78dbf164a0f7c1f8814d028636d46db8dbd041633a4198846b01d6041405c823f120a0172011c3a500462bc405580f9020203cc20083fd09ce037c34986750ce21b9c34886e309fe0dbc48c814f8b9e243a06fc35101e6040407c80cb018e1a4c348827f075e245405b8c5d192a34c469b89e3121e259c23585a70e361e0c1c984b9098d02ae33a86e3029e17ac14281850dc6053c05586930ce21a4448782c701bd06160a780ab15e2008c05b8e050cea1b8c2f5867916ce36340c281c11bba0b1468e8b3d1c6a137c67f41c1863637120c2c6911345053e0558af1029e02dc06f8af1016e09f401186e50d2219dc0c293571a9612140e985190ade38d20c2caf1004619d433885cf0745053e0558af100460e9437286930cea19c43488677121e169c2e78d4b030a120424281d30a3215bc7098e011c3e23ec3c2878b0ea21c940a78d3d00c62b64302414f8d22205c0a78c851bda0fb42148e2a830b02ac578832481bf070435f40ab95e2108433a86e30bd60a22011c6750dc602ac2f5802325e60aa407e80de8047074c57886750dc602ac34986710d2210e420f890f058e111c35686910cea1b8c2f5867904fe1afc5b389a30d221a4c44882910d3619dc22a81850bf214241488022830b10ec3c7818488ab1a4434989e3112219dc20884b119ee0d1a223caf10d221a4c4ff44398d2227da20fc3271b89))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec1a58e0b0f6e32c2035c693007e00cc0ff80310046169c00c808d0b8201bc0358dfa811b28b41fe836680df037c2d386930cea19c434885c90bf60e9432a8e07011a37ca01fc031004600642e285c71c46195471c40338062008c00c8033007b322463e85c10caa3232019c031004600640198dfb1c0a170432a8e06806700c401185a70032004c37386e3007e17047118a2d06ce0ff401e824f1a821edc01b88130066385a01fc0310b4e006434986750ce21a442e485fb074a00fc035806f1be600e4046c8f50f161c94409406f8caa00c2035c0131456389c0358de6807f004c37386e3007a093c3db803f1a6e382c01b8b11102500fe32a8d431c3200dc409803385f64e12018c0130032008c6d585c51b3236840198c9f006234a40098c65006e00646d08d9907660d9c07585a7007e0fac6cb821511e900fe00c80131b4231946cc83b306ce0fec3db8d9d066a02fa019c0131b5636840188d290d261b9c34886e3011a074a018c0130d261a4401e8605054a07fc6cb8031193e08a40ae40238026008c63280191b420f2c1b385d50ca236b42e3840102aa004c6c980238baa169c00c80230ca6195c71385c71bf60ee41b383fd006600f602b86048067004c51586930dce1a443718d37006e0c2470587b71962093c11887f91229008e00c865718f900660118019013e00cc01e8c81017600fa01ec09f003200cc0118013007a36946948d970097161c01fc6930d221baa01ec019009600cc01180df074a1a4c34880e900de1c6c908803d007e243c2d38429093a2bc44ff89e313aa0d7c6978a151aa500fe02583a5004600cc06f80e9003201bc3918773013e00fc2d388ad0ca6350c6f9858715e2179a01ec023013e34ec00c80331bd6161c3498691022500ce02583a5013e006401183d1007a04340198c810156025470740ab8026369469d86930dce1b8c1a087b708822004079880f049e32d4578811a812b012c04f80331902004c6d280231a7600dc1e88dff00322a0c2d3803e806700cc00c85d500960f4404f89d903961e3a019c0ab012a0394011801900960f4411f8101021e34c464a80330205043e37180130dce093c3498163074a1a4401b88130e3a4a140818ca904620ce40c087bb15e2099466841038d261a440988a828203008c00c80130d261a446cc8d29006e04c418440ab812a0394011801900960f4401e810d074a004c3498691085a127424c8451047e04046cc8d29006e0c242eb80aa8203040c01b88130e361c743bd92850cda32a45418471066a169c2d5840f103232ea04ac0e500960e940118013012a10b422084511a66367413e8cac812b0394011801900960f4401e810d074a027c00085d500261a4c04a80f513b21edc0288df71a6636741be803710260cbc38d8783115638642408100812b0394011801900960f4401e810d074a043c0118af10dc6004c373824f0d261a4404a89151929025657886910129046e2fe8691023608c41328cc4821f08fc009818101e634cc6ce8cad016a4c2419c40f38dca1b9c079889900a904362ea86750ce209bc2e48208820306fc25340e580960f4404f81c08097012c00c409f80321a4c34885430046004c37386e3048e027a05dcc5d0b0e31c204fc3d9007a02ec137848100461b8c49f80e5013e15643b340e595e21a444b0409f8026027c64f8c950456326a05dc3d90032175434986750ce21a442e4890e807f082400c403d8032175434986750ce21a440a74019820200641ec83f11c0a38d426f8cff028e371200cc1010032126c3c780190ce219e433b867508fa2b7c080849b08fe1b8c24086150d221a4c0118d3b01ca38c471586d503ea17643fa40198202008c3498691003238bc69d83db01ca17ca00cc023020200f40e68019007e04341f380df074a004c37386e3048e02ec38d810f02ef1a4c34883548177004c37386e3048e0f9c08180bb1afa133c6c4410382ee34c205dc05b0026076c05d8d991b2e0cc411784d7020606e467240bb874a1a4c34880e904a608ac03787230ee209ec18780ba821b0e940098dab1a820ffc70280e9006e01bc38d878311f6385c10e8800807f00640e68101074a008c00983db07a236ac6a080df01d201bc38d871d24224a1450a8d691b1a046c2fe8649007e38e43018e16807f004c1ed8dab16121614216866d197100660e68101074a008c00986e50dce1b6c37185a7030a0f6c1e889f51b56037c074806f0e3a1d4446b85b51c2e0064197803f021a13141b0842d086632e41238736807f00ac70b87a5030200fc3de8cb883b3350400986930dce1a4437181d3849e0d520c2c101030a0ffc2d3803d0f1e127438a856d18ce082a0c2c5a7030907360808c8907b607060e08c74820b091c1aa410180461a4c34881050bf632246a08e2f039a0a1201ec03d020232241f88a18820300f408085a70026074c0ec83a507b20f941f88e051be236ac19880e9016a1c6c3c1839308ee38d20ecc03d143205546e241058d2204120e9c03d00461a4c34886b11a8100f601181d3007a34c469d8177899e34f2087c013102634a201ec10f007a04040e98c7502ee0392087c03d074a074c08085a7002600dc0878d991c0a373c074825700de1c6c9088a151aae1704703827f1c01043e01b810103a600f40728013021e0f9c6d58ddd01d2) (ReplayFast.packedGroup 6 0x8202ac29f02ea0b8402a82d48043008414f817505c246ac02ac68d00950086010810503921c1a010c22f0042095c02a820f0c5e025455b823e812b083c6f781f680ab08bc02a82e10c460b6414a84ab012a1a2c17481670886087202ac231045e015413c820e80ab08bc0ad80550f6a18ac4ab4055845e056c1748124804301540e48021041e001c170819b0c5e08ba0cdc3070c4e073c20386070cd219ac8b382a102b607b425592f90561022e203856880ab0a7c0ba82e1043e066c025808b0d120d3431382db06c601542d1421f82ea0a7c165421d843a09040478220839f375410f403d839e08d401e82368673123443784a8866b263c2eb898c866702d44c7432f862643da193cf5f0a163e22192c3a526910c7e1d8836686370eb41b3431387660d9a187c3b706cd0c261df836686070f2c1b3430187720d9a17ec3c306cd0bee1e3836685f30ed41b342f387920d9a178c3cd06cd0bb61c4836685bb13bc1b342d38a0e130a0bec50702f9012e28d804a8597147402542c78a3e012a162c52100950af620e804a8577145c025417582ea012a151c4c100950a7e293804a84fb148c02540718c3e01c204bc0d9012d0926311834e80cf1b3c033422b85c209f204bc0cf012d044e343811283ef087c29a83211bd209243158803041d076e01b887f0456076c0fb429d8bc60d9a148c6a10df50a264c389951b2a262a142d0951f96142c84c419787f2065c1b3427f92e6267444b863c824f049c1b341f5900a07d213ec29d1c5109ee03e8215011e08ba132c2df066500fe1cb803e84af2bc44ff409595e20252129caf10545092657884be828b2bc40a2424195e22e5a11fcaf117d908de578892c84632bc44fb422f95e22832110caf11645087e5788bfa843b2bc4620421595e226da107caf1141106ae312836b035508367ee911f0a1644620cdc19b0095082e1c283828413184c3a7824a83f3188c2bc85eb0c8609ca0fac22106cd07ae5b682a083c32d8c4bc41d98c5211845ba845a83a7338451e41cd8caa423a0e0c519009506fe5278b0483730d641b3418589d60d9a092c531024a237a0c0d0dd21ae142c7e840f381e60dea0bbc28713621e9c4d941739cae142c74b41638e260fec1b3415d8dd22d4a009c0130595053e00982f0829b004c1f0414780261112098c013053d046e0098a5c8233004c413411380262a8a087c0130d4d0436009873a820b004c41441038026202a036c01300d90406009882081e7004c18040e580260c0a06fc0130721030e00981ea8183004c12040bf80260d1205dc0130ddd02e6009868e816f118c23f8e1080ff1494025c07f135a072402540b58bbe0d9a055c2ed0625027e17a82f3046d0256315863502e501be248836680972624037804a811b0d741b3404b809626b203fc98900df0c5417789ee80d7004c0fc404b8232011c28080d706ce012c21389ee809725cc4a38b15108e276a01fc4010806292c1ca837c806703041b9403186ce2d0c250909680331b744e540138026054400c401380321a4c0188dbd00260d9c01983bd076236d44f58db68067004c349869116bd004e00c801301723712009c0131b2600c432b8dbc8063006434986750ce21a4401883f507ba37140a7801900620fd46e283e91b6a0fcc6df8063009634aa018c6930d221372011c3bb06cd0066011801900261a4c34880310b4e00cc6328d711a9228ac67592110e364d241d2853d0bf636aa019c6910062169c011801900261a4c37386e3006607fc56e81d700d628ac01f8d5f041a484438d9349074a14f40a6403f802628ac03783670cae1b8c00986e70d2607fc56e81d7002e092c17f87a90b4e4d2438d9211041a00fa037c6930d220e942fd85dc80d71b8c00986e70d2600cc0ff8add03ae092c34880310b4e008c00c8c7d18be195c32a820d191232343af85fb0b7e1e2c1d2806a807f0e946b485a7007e354c378871b0f0623d46ab85bf0caa35b201fc693071e1edc3eb8d571ab602a49c2812f0f16330439284f4807b2bc403f40338d22008c01885a70032004c34986e70dc600f401f8c7d18be195c32a8a15191232343af85fb006616fc3c583a5049e01ae63a88fb11ea1f9a01fc0310d22008c01e85a70032004c34986e70dc628ac01f8d5f0cae19546b48d6d0bf600cc2df83a5049e355c05a871b0f064e1447a8d5b0f6e354a01fc0310d2200f401b85a700321a4c50a92110e36204c1d2853d011a17ec71181d90de210dc6f8403d8b4e008c00c8c5d1a4234dc38586570caa34c46a085bf1a8500ce01885a70d261a442fd83a5006617540118019002600f46328d291a9228ac107869d122900f62d3865502ee31746908d430e1616fc6984033804600640098c7d1abe368469b8a2b10b22852018c6910d26243c2f9803103da2bc450287a713fd00c600986930dce1a4437181051a81008e00986930dce1a4437180230be6243c01880331a82091c48a895d0bb2256a019c0130d261b9c37181e303c100c6349822903fe004c6d58d4104563632011c0310046006401e8023007e02340198031003201bc035408d80321a4c34883a50bf628b2037c06f0b8202da037c3670d221a4c061830f03fe169c33a86710b920fac03786551a8638c448a84ed143a25ba037ce271bf634dc12c803710261c6c39187830ee2)) (q (ReplayFast.packedGroup 6 0x1c04029c5290abd01464b282ef008700f44b44041807a047402c4037811a131a006c27d0abd00160068b3d0042001428190f321ea134c7c2400d804200f4002870d001a43dc01b82c30f3a0174020908b0ca6057c87c85e521c616bc4d98c7f131d0106010803d000a1c34281800d006e1e7402e86c90d0243dc14188cd25e643e416c92ff0b5a156c865403780420014281800d231e1b74364867d110a43dc386859f066a00f40af82430bae023c4d9400d804200f4002870d0baa17bc006900b006e0a0c0bc8287211609dc537895c806f418c0108229001a00143868503006e017402086c70dba1b8410b4041804200f4002870d0d0209b416c84d1219500de01080050a06057c006900b0baa43cc7eb80530e3600dc74083ef07c6014486c90e300860cc410084cf123d00de01b8072801b008400285ef0baa338417f87a903fe08a4006802f03c6418c02e80411d02057c029871b064a0ab40748efb0476422a029d299127a2aba020c03d004200142f78ce10f520bfc006802f03c6017402f906303ae07fc16d82291fae0fbc1f190d921c60cc4028804103de1d943d18aaa808301040a48f3880a304240838f8502723ce2006c021000a140c8798fd700ee015c02780531d02436477d81831e72038c0944005807a001400690e3090e21bc0fb400d801a001406585411d0207b41c08215063605140da87ae800b035c006800504f60e848718051028a166410a4005801a00143d782ff234a054c11340d7801a078c914922b04de07da006c021001a05bc0bf8627000a140427380d713b627cc17691b521c60d440d8417f804200f400285010506422c27c80d7800a139c06b400d8042402c0028501001a225c87a80b18a6a057a006d00b000a08a40ce908b001a3bec0bf81531d0100363098e8110fe1c6c058921103fa169c104800d142a0172006c021000a1af431485c10b8a051422b80df0019082601080050a02083c87b41fd8bea191c87b419d833a3bec01e821104d209ac0fbc38b02bd067611480511d0205fe058842d066d01460a98005804200143548a3f0d8e1b7437080510c2601ec1268021000a28fc02886a90d8e1b74370807b2016143487982dd112d01ee10481fe80a30084002876121e63a0418790e30b8a017417e90d906f243e451f85a7071e2b9c8058051107a3bec908871b05590016879817f000a07dc7404005807a05fc0ce805d00f6402c00283a1073e036c437802b026a23b203dc17f0742032c2a040058c263bec03d80f90c1e422c87c8653000901ee0bf8b3f00f505fe87190f305f20c3c740808321b207f401e90f721b205fc84580c90c1e17d487c859907a62e3c04c818683ef0bf48e390d8839f00b456787c0839300f40ff8179030e0a0c0e781e082bf27944be81c90246057c43589f8839324bc0af89f9095e13a40e480211402131c693808d13ae140c0f0803d137225f4561899483c300f40ff8179030e0a0c7ff41c9807a24bc4dc81c913ae001c0c38318839300840af89f912fa13a425784c706a206e428184bd1a3626520afc9e512fa072c4ca8847125d035e2528552812b2794023c03d1356023c4c3403d8042035c02384e7007a0784010803d01ae072404a804709ce21ac46a815f1b3624ba01ec1f7012a00f466e41f7804208d44c581c9012a261c46a892083c30a8c4f2403d807a07244f0809482bf00f404a84a513c1045e298829f03ed02c61ba835b21b102be0d2821c812b008406b8021012a25bc0578046812b19740e482bf00420b4415a811712ea189447280950161045e16882b5022e2ae416a897302be4b046f4832105d2078216ac2350041045e08b802085a325bc010804709ce25f44bb84af1b1e132401e8972854714d4151415f9266057c53142b5856a0afe06b8020856b0a7415a808d12dd0ad64b78021008e139c5c042a3894a1532061c02126ae030c3448912835706ac72d42a1a252142c7f0429582ea214210fc21f1bb505a61708b310c46295c0b484aa851b26ac27489ae84f7008435485e90d8a215445b4191a6ae086406c819084f3262c274898684af3e3488184d321fd094e58e9065115e084a120c24104a63a3417e911084a7020c18d8e9284834434745830f220d063604c818d140d08fe73c90cd061e0bf486391c7218908de03282b50bc908c666e8b1e845f450c8a7830f1d69088601086c30d52049a03ece8321b60c6c8724021860e0b5c03e84af004208c42748ad7046d01f613d803d19ba01f2010c02104a608bc13d803d05ae3654118421f851a33da0ecc04b0c4e1a24151877d0e3104662858fd281e71b043a385e90bda1d04042874505a20f3a05dcadd03c6170a006c1d906ea18a445e8119001a1b6417382e30f5e02ec02886a9048a14343cd40bb8d5203ca006c3750c5202ec5d2800d06f504665a383750c521aa436986e10e061c045d2837b059e0d0c65b80c30232032406c84ad03a907661ba875511fa0cfc0ec40b7816e128210ec53f15d1085610a8301063e3a0210ac32f1d0d083e14e824283ef05d402541af835e24320c1cefb1fae060c79c41b780520a6c0f281b71219073e7fe82f31cb906ae755850b1d69066e1798e7c828b4364740831b21c500860e4821500fa00840a28d6b045d059e13b8316824b0a9c26282be812b47140d540218396) (q (ReplayFast.packedGroup 6 0x470c7354061880a18ac085805d014a03d4005806107aa00e42db823309d21f3a030c0610caa415c8428603155e223c23a4061885e19548424009817200245768a61019243c2004c0390172423c00280ed08d6038400580a501ea043402e8061220643c40328a310bfa419486781dd00123f6459e88b2821b04341379102821b03d49ab40e1800a073405cc039099e002a01cc0a5210e02e40028aed14c200e487080c981fe2b4201cc0f515da2e4c87580e121ce03d40648aed172643ac12c8b9907ea0f9c5cd8e7d21aa03a429b803881eb067415140c9939a2bb45c990eb04b20324070c65321d103262398a6107ea0f9c5cd8e7d21aa03a42198ef701ea00e40d38fd30316075201cc039045a1c6c53440b9a10e029400580ed0cae195487490eb033a128c307805d21ce11b42a589cd05ae032405c90e0819301942fe8a3120be431c0d6825a81731014218842f1dee4354188818b02320a7c8708431085e3bdc86a8cbf0146062c163867f068604e40a4837c816f032409340a5805a002a03dc28109420012005c0e1044e0d641518129033a1b7436f86e1001601ec84681a1000a128447380b700fa43ec228815f03561ebc127407b81c20a8c0ce822702520aa40ef800500f61d3c309837280f702945ca80b880170384151819d0b7e439403d810d0016001407c80a480f7038415185bf21ca170402e822702521b8436e819d0baa0d642d3908d00f602940028481179501ee309807b1dfa2eac80640e181c243ea085c6190c3a1b7433e812881c303840af853513e5038608d806502e6038408590fd0236128c02e815f0b66136429a8973037a262a0d5c535070d066e56b892682e71b74374861f0c46184409481e10cfe14fc0e0411ba1fe18d40af410b8216046c87f85ab0b5a4394436805c8237175413486dd119208dc421410b8baa09a436e80dd05524d5c846805d0ca616bc87f80e1846e4392064c0b9014a03840cd90e4817302e401182f31cf502e686d83091d05029604283131d0502860508e7d05fa4352050c083061e39ea048c26904a20c5c14c84e921fe43942d590fc802b090c2af86e9002a0544012c0f704860ab409481610a82102200ac0150486157c13e85290a561bb404880250142058c8d980a5035e46aa050c39f00561e945a84025814208ec00a82430abe1b5c048811b01420054121855f04fa14a436b816323660092050c243044100962c8823b017202fc16940158486157c00a868102520544117827d0a7e057a00ac2430abe14ac37486810d1604a40a0809103d209f4294801506fe0e7c8e383a10056168c06e80cb01b60aa405081511a4607dc064802509e20c2448d8a4d13ad03f60af80990521032608581ab05fa01ca020c0410bfe075a052c005019208041b38e9306264442050c24301b6159c2af402d830a0b744ed4029805200b405080a4819b1bb40db807e81930bcc0428e7c81430c6c05040c7837e0d34583402d81060bf473740299cda427c18790a4800700b406591a50005009601182f302e63a72001c00301fe03dc0b180cb0192088436e80250c9a0cbc06640258052009400b8127059e0b52001c0ff01ee058c07880fd0196031c06480290baa0c7c731842d0c9a074417c9357026a057c04a81850672000c52689f302f20c3419b422f845e0e2c75380851d710e2e1798313228d08fe1b3823e863f03fc07b831f02c50ce6252807285d708041758120863f06c406642a18532023418f410b854244ba01ec03d02150a3601e828c856300f419c40f3807a0ac2010c03d01e600820bbc03d02ed074e01e81d2837f00f40df4089807a0222052c0a5004105c60b88020871300f467140a181420082008c03d002102460488020870f00f427c432b807a0caa1c2c03d12110ace1598020830f00f40c3438388160082128c25100410dde1bb802084bf00f412f40c5807a03121bdc03d08b10de620a8020813b02740104373807a2ea200ac01500410dbe286802086d700f439542a9807a0aa21b3c03d09a10d8e01e8afe86c300f4979435d807a2a5a1acca3f00410d56513802083bf00f40ef40a7807a029a1a9c03d14d50d3e01e886e85d700f4175434d807a293a1a5c03d15c10d1e01e8ad2868b1fa40104341897a008219fc03d09950cc601e8a9a855700f4155432f9382008218fc03d0fd90c5e01e855a801700f40054287807a0a1a14cc03d05310c2e01e8942860f00f4466430591ca0082180c03d0d310be601e848c81ab035401042e38736008216bc03d08790b56489802085a324d401042c38f56008215fc03d25e10ad601e9240855b1b2c01042a38ec20082141c03d0f3509ee281802084d714040104269a31e0082126c6c30041090e380802084771aec01042358d6e0082113c6a90041087601e8980842f00f44d84215807a26aa108c03d1351083e01e8a6c841300f44914201807a0c120eac03d03a907f601e8b9083ef00f418541ef807a29da0f1c03d14e9075e01e8a7c836b00f44da41b18bd200820cec5ed0041060e01e8ae282ff00f41414179807a26ba0b7c03d136505262f78020828b1b0401041398d920082094c6c70041047601e8a0e821300f44a841078d7a0082071c03d132d035e44a827880ef008401e838c80e7446c85c90531d6631147d6405f80a20c5402140598042) (ReplayFast.packedGroup 6 0x122c32c80e10006122c00e815f0c6a00943304009803a0024005814900061754070848b02be29bc050400b8016006c1c084cf004e017400680e1003a01d4012908e804f002c00d84cf09ae03840c88f888037002c004800d01c200740af801b007205c4013401b827219f413486dd001600240708003003a057c00d802680130024052400d803a05fa004c01d02fe0384004800d05da00964ae827702dd0036064908c8013000c070895921ce439412181290cfe057c269853f1f02155c59e804a8007038400e8009000a02940bf806f0006423402c832a80070014004800300de02dc05282ad0c26008c0b0801d02fe2a3c19590848007001400480b7014a0074001800d02be05ec14382ef00b20d6c1ba90c521b60d3c04283a121a9000e2a08cf3238a0cf40248003005d003680680850046401c8e390048013057c00e8009055a05240bb86a1001a21f443c898e801b090c29f800c80130014012801d02fe002c01a814902e209a409c840100121b7433e8b5d080a07b4031813b00ca069406b8976806b002c00e802702bd009600e815f004a31642da91c50682002c013c177011e09e2012c487069e037446b8025029204ec13481390dc21a041ae80ec804b002c00e815f03fe06a40bd8287112e0bbc2a590ce803b021c02e8045004e2cf401e802501b6119c1548137026a045442083671cf23f3c8418f3304aa03a401a801d034e433a012c03d004e021c02e80e1045200fc0128361060e04d401585b506ce03b482e885d0bfa1e62012c03f007a0114012808700ba038411483671cf2420c82e825501d20774192871b2532088c2fe8090807f00f40138b3d148100f60138b3d151a0b641004027808a038401382e905f2080416f82f711f206cc0fb8159007e00f40c48195025a092c12282db0c4e0bfa01fc2df048601ac1b7804d0cfa092407e402781c2009c01f80650c4608dc183804502b201fc2118941032a0d1a01fc02701c201943118237048604a434087c100fd009e02280e100c200fc2da802702b2072c3d2402780c2038446b8045004e0564141810b05ce062425580ec804f0184070803f0b6a009c022808702b21e941398068807f0184022802501a2032c06d82a908fe0e5403c81d502b20624095812d005e0b6c256809d025a0114012803f004a038446b83d50ff6013404d407988fe0aa412182ad058625142af81490dd214ac0ac804d02d90186070807f0f6a057c04c8256808b0094030836106f6011409f807900fe1f04340829b025204e41b98149083101e60228061004a0aa40708c5907c62184134807d06e5011609f802500c203e4022836100f202b409c80af14e60752057c02500c202b409c83e301f201141b082a9047a01e41bd815f01c20c1c287808700ba08a46508005064612ac17582570a9618bc12940ad80c20384183836106f61a0433e87c1017101e60e582c30159018601280af058602bc121802500f20fd403080c102ba157a060c0ef008a072c05640af804a01e41f180af0182002401c80c7008a0c8c09f840500160b1426b8326818f018412240c1804a01e453980610c5203842e1824702520b7c33e80c1068e27a2060c2010b8604a433e80e101731eb407640af80c219fc2e1812881230194076407982be0ab40058279011e0a32030c0e1010e01841348139055a1b7436f86e10cfe19f403c8861238603ec477824b017212b43b3821b018201941008091038202bc867407980c209a437081390cfa19fc36f86dd00920094070807d07ae01e41b68203049612b4224821b00ca03041008091155a4342060c1b7038101e6070806100fa0f5c012807901730ab400484050072002c09c867d0d0209a437086dd01c2057c30d8aeb00ca133c05c82d90f820b340ba40b982be1a8404886fc80fb0ab400581390cfa09a436e81ed01c2057c0cb859d11ae08dc17f87a90c3616d406d813504ae082c5be81250f9d0186024802501c2057c0a483e307ea0fbc0e982ff0f52080c0f3807d0dba1b4c36f86e1048608d40a7800b00c2116c539811105a60aec15e82db00ca0804063863680c3001404380e104520024202861b00ca018405c910280fb012401283ef07ea0f8c07b807d0396030437486ed0a522baa060c02507ea012407b83e307de157c03e407f86ce433403f90c681372aec04d407f89ae3dfa03ec00b004a052410181e70f520bfc070815f00fa0d5c060852d089601fc066812f02fa086c100818100ca031e45184c5012903061ab86ed0dd200140e980e100122bac202829f0326186c16d818100ca10bc04d407d825219ec33f802502920bfc060807d0012101455d81c101ea080406380b9219d03d60af82df059a13ca04dc201018e1fc203ec62908c90096070807d014a0ab42fa8627004901f607080f5016e00144ac807d014a17d42cb82430b22026c086836104be0cc41bd806b01d9043607080b7000a256403e80a50856090c07a85f5086a28442cc8597049e0b7c100823e81eb0ab405240b7891602da043c0f5021a021c113835902520a942e1408781ea021c10c826d1192005c4cd81cf01db057c04c80ec821b0d841548a8681eb105c113835902521b743708919017503b61b390d2814325dc4fd8abf12b901f6050807c81c3089c151819d0252090c05240c9810a020c1878005210a)))) (q (q (ReplayFast.packedGroup 6 0x253c13b8ffa804702ac4bf40198c6a18ac3178019164e060c5948a5b100605ec5118b0d1b5e24e41708dd702cd0066315862f004e089c01185d5053a035400c8990804f18d44c7402392ca008c0bd856080472644010c99b0c460b7c3da82f715b900763ae87b50f5a0dec345831c8007055c001401782aa000a008c3290005002e0a280028013000c0058011001206740a881b1028a169c1ba802702c6171400b801d00460084014817f23060e241548807045207e4682802d1d16399c58d8213055e0504726402d85e644cc8398753225100a673682f32145008e81f82f31cc100860018017001206740a880110362002c1ba802700423a6432a8ea08043000c00e80170012067400881b100160dd417981411f36134c897401d800600240a2819d02a200440d8800b06ea009c01e8003001206740a8800b03620dd40138017028a44e400881630b8a4104131912d1d3603ac02d846f0b4e05fc8c183890552201c83a822903f244340ee8d052256164c301876b0426238c3bc82f50c7d005e00481b1033a0d6c005c003002200240ce81510362051400586850d0e1d1c3a280210046053439a80e70581002e00b8009033a06c400e8095005a00a44b98123001608c2016c927005312940f8401d800600240088329028a014a00bc00300120ca40878003002e002419480e5039606740d884a504fd005e0018009065203940018011001206740a881b1065205140e581050392011c0f8827e8023000c00481b1028a067407f801109ee05441ba80bd0282005c1208095007e06e404683628023000c07f8009033a0ca4113801d08fe234400881030402113c09840118012004424585d50cc1004600e8011000600240ce8329028a01dc04685bf030e03fc23f88d10b8a00a447e8185007500a63aa81a3038100760018009033a06c419481450baa00740a08029023e00b4645804b00ee004401a8185050e407480f84df1ed100d602280348097066455281330fc501161a888630fba257a016c003005211340048329028a0504081820106ce0482014c00302960504004819d02a206c41948145005a0e1429480290206080412082a10556010414c8123159900a60018009033a054419481450baa322c01480770022023401fc185224609c489a402d800600240ce8151004203fc0d88329028a17540e580e50952077c0828481069e00a41208187054200b4304403b8a7e44d2010c003033a05143a380210e6a020c3a0401d81fe00240ce840d1796070c3108579065a20dc4e54017836607da004c00302aa089c12686e10486005c01d828306960d1c00e80450c9600fc0044045928233bc1a440098006089c1268243002e002400e803b068e0d2c14186e10dba0d4c0a886d30c96044c2e585cd011215f407880ff049e1ea4080840300d90076113824d048600ec1a3834b0506005c37086d30dba0074325803f008a1a240a7403f844e00fa00ec227049a090c01d8283002e1b8436e8579008a0cbc168804b003a20ba025c34b16c901161b38227049a005c00485cb0c560a440af403f88be15c4164403b8006005c113824d0dc21b741a9814b02821b7c01d82a905ee0afc04b868b0f8200fc0c5842503da0d9c3e08227049a090c04092c102bd00fe0cf80a3031d00ee113824d0dbe1b8400b86dd06a6090c01f818b015200ec00481f3060a076425581ed0102057c29884cd130a22544b6403b8006052c00b8227049a1b8436e8353028200fc0c580a3031e02a40dd81c702a2090c01d85cb0b9e121c5098413044e093437086dd06a6063c2e784ab0dbe34141658243008a0d9c1428657041901160398367062a0a3201fc227049a1b8400b86dd049500ee113857916fd006e0ad8cd302e9005e113824d0486005c1c3831902f1005e0018151007e005c2018351003602540bf84e9016242fa00dc1650021005e01f8227049a090c24580ff002e033c06c834715da2f3c00d849f001d005e001848b02a200fc113824d04861b8436f86dd002e0e6447e84130d561f1c0698cef003709fc0588550802f089c1ff801b044e0934369803b017e1b7419792290186005c2be92b306fa110430d403f844e093412186d3007e2f2c0e2848108fe030c2e6403f844e000c126824302fe054401f8045094a0e1a022c17f007e061c02381f1070d00fe01f804521760bc4739404585e60bec73b403f9cea42e418190c0807b0dd41ad84f0804f06742df825d004d00e613b894e806f17541998227070500d613b894c804f000c0b18145040900760a48a32800b248417782088007000c0a1800480131b8436e80bb04ce4b640794005800a00244c58179011e27e200dc5cd08a619049594005800a057c6c18d95130d001610a801b0012000c273801d095e00140d88037042d0016252800503be057c29a8321211e194c88040258926295200dc01b003b09ec001401b801201ec004801b131627cc0af80b302f1006e004801b003a10ac00184a5000a077c1588959038a4d5c5c9805d004e041c08280e506ce21740129082804f00240ef801d00ba009c8688f8b1d0e42444e482610279009e00d80b50c8e0ccc0038025012500760a980028037000c13d80950012000c27384af0036066c4b9401b801212941c28004801b28bc4b2400b811a3452004c26b0007002415680030baa) (ReplayFast.packedGroup 5 0x99402787c114620b92002c2df00360012016c017000207b40f540238396000400b81ed001b025415388950019005e02f815e800b0794001804900ae002400b81f480070c04115802e80030004001800502be0a742eb80230b06023c00c8290804708740b786a305c64afc0bc40038006008c3cb815f000206347278797031a057c00091c1131d008e001815f000222844fd40038046000c0af808f1319000e113838300021ad41bb83790dba18940bf80d5049a12841598e63000648ac1408e9120d600c40ed90148047008c01c8023044e0e0c0af8001030607f435192be8047085c3cb815f000208740c68e4e80030014000815f05d2008c01a8215006e00ec0198797067e0874016818d051e02d467b827b06820dc41b48209159e375414a403b82be00d401b80330073089c1c1821506ee0d440b28178806f00d400285d7001205ba01ac00502be0bbc01a8583066a089c1c18288806b057c17780050046000419f8033006a1e5c4c8862f00720ccc01b857106f2003c006833a807300d419f82ef05d209ec1a0837106d20d445678dd51a2e0a54490402380a2057a002c00500460e0c113815f00530144012c8a112ed001601183830d02089c0af802500520ba419f802d0c6a00cc01a84af1baa0a5401c8ad7000900e62b185b8806b085417789868067085c177898c805b263c177816e80530094011838303961a54113815f012a1bec00c8847011e0c2a012c0230706089c3cb80fd0046090c135835506a2057c01282ef0396025468b8920804b08541a88d1703960822011c02300520a3c012822902be1a8c01d808f005a06d431180330dfa0adc26d84e30cdd00ce174816906cd00b6351828f0572023c49e80351bbe027c3b44029805a00940af80230d461bec31586350c5e25e400e8028805b00b401280230076057c174804105de05a40f189790c5e00cc145820e805b25cc012815f00461a8c01d8797134a2df434486fb0df2045c020402582be008c351803b02fe00940168797001e25e40208768805b00e4177802c80730a1c08e80c520010096011803b02be023c44a82870f2e003c08481b50c66038a011c039004605fc0bd900106d615844b2402382be00e400c803b05ce00f454e86230cb6196413a875d004a008c10e403d82be00e400c803b0cb609d43f9803c804b00944b940398076057c3cb8039000e00f64c5899114a6261201cc00f043a08040bf815f007200d427d909a807700ec4c5892713b6211c4b9403b812a36540af40358c5e196a016cafb008500a60048abd03de14ec5324019803218d4315862f1322263c10e880302f605fc0ff820106ce)) (q (ReplayFast.packedGroup 4 0x82400882e9067e05a436881b5001218bc55b8054800f08741478215002206c4313816f000e0ba419f806701be0a4c0da8cf704120024045829e800f18d472740058002000c002815f03da002c2ea8007131e22840b5833f26ba253c006898d02920a4c4c882970916129400a898a801b0b7c4c3815f0022175446c898501ca029c490821f1321001e0008003000a261c0af81ed0baa06740d88019131a05ec0468d1712420c54174833f02d22a744c8828b13090016047815e8007000c44a800302be001417780010baa25bc00689751142001a006c00302be0014177800103620092002c043112a000e0af80030002175410e8965129e001411c81b1004d002610480e50421000e0018964800f163c4bb819d0119000e0af80010baa000c002c5611319000e001800d000206c40a48011000e004c1a28065031a081c1b24003800206c40a485d5001a001c1408a6f131d0006004802d0046005c0af800103da006c007800d00060bfc68d898b000a261a001c00103da005c011801b001a00b400782df031a0194313845f03f60d4c0038003005615d43be82810942455444a8332801f00b40118017000207b4007800c803700b400b800103da006c038861f044a0cf409d88a512e228c400f800c803700b400081ff0f52188c01083071282) (q (ReplayFast.packedGroup 2 0x57c0028215043a0a3c3518007050e04240a481b102de33dc31a820916260cfc6dd8211037201bc21f400782be0874351828f042a000c0f68001000e085c67b800b0df6000400181ed02be085c0058209042a004431586350c5e0ad40b781b5001203940ce801d028e004c1af8b3b00de0804250910a8017) (ReplayFast.packedGroup 1 0xaf8001000625bc2ea800512ea00a40ce808d1702000c4b78001005206740c24005800600040d880288007000c00080110baa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32581 : (runProg 6 (evenMask 217) (s32581,get4 s32581 0) p32581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h58 h61 h64 h76 h80 h84 h85 h90 h91 h106 h107 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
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
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s32581 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4160 u20 20) u84 84),Z7520,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1869,(R Z5764 u106 106),Z1869,Z1869⟩,⟨Z2732,(R Z6642 u111 111),Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4371,(R Z7677 u85 85),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5353 u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2013 71),Z6014,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),(R Z6843 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4670 u127 127),(R (R Z7766 u28 28) u111 111),(R u71 Z370 71)⟩,⟨Z1582,(R Z5459 u91 91),Z1582,Z1582⟩,⟨(R u76 Z2287 76),Z6232,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3302 126),Z7003,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,(R (R (R Z5089 u20 20) u84 84) u91 91),Z652,Z652⟩,⟨Z1765,(R Z5610 u106 106),Z1765,Z1765⟩,⟨(R u121 Z2551 121),(R Z6470 u85 85),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3635,(R Z7250 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4192 u90 90),(R (R Z7568 u28 28) u85 85),(R u65 Z27 65)⟩,⟨Z1044,(R Z5215 u91 91),Z1044,Z1044⟩,⟨Z1914,Z5819,Z1914,Z1914⟩,⟨(R u126 Z2806 126),(R Z6680 u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z289,Z4447,Z7706,Z289⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5378 u90 90) u106 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2077 u120 120),Z6060,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6862,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z450,(R (R (R Z4906 u20 20) u84 84) u91 91),Z7798,Z450⟩,⟨Z1641,(R Z5490 u91 91),Z1641,Z1641⟩,⟨(R Z2347 u111 111),Z6350,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3355,Z7049,Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R Z5111 u20 20) u84 84),Z705,Z705⟩,⟨(R Z1816 u107 107),(R Z5646 u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2610,Z6514,Z2610,Z2610⟩,⟨Z3799,Z7273,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,Z7608,(R u1 Z44 1)⟩,⟨Z1119,(R Z5291 u127 127),Z1119,Z1119⟩,⟨Z1951,(R Z5852 u127 127),Z1951,Z1951⟩,⟨Z2863,Z6727,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),Z4540,Z7728,(R u7 Z317 7)⟩,⟨Z1458,(R (R Z5414 u90 90) u127 127),Z1458,Z1458⟩,⟨(R u121 Z2128 121),Z6118,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,(R Z6905 u85 85),Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4978 u127 127),Z7823,(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1692 65),Z5515,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,Z6394,Z2415,Z2415⟩,⟨Z3425,Z7139,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5132 u20 20) u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1832,(R Z5686 u127 127),Z1832,Z1832⟩,⟨Z2646,(R Z6556 u28 28),Z2646,Z2646⟩,⟨(R Z4064 u91 91),Z7326,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4300 u90 90),(R (R Z7646 u28 28) u85 85),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5327 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,Z5980,Z1974,Z1974⟩,⟨(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),Z6810,(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨Z334,Z4628,(R Z7748 u28 28),Z334⟩,⟨(R u126 Z1536 126),(R Z5436 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u43 Z2208 43),Z6184,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 Z3203 126),(R Z6974 u85 85),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z611,(R (R Z5071 u20 20) u84 84),Z611,Z611⟩,⟨Z1734,Z5577,Z1734,Z1734⟩,⟨Z2507,Z6432,Z2507,Z2507⟩,⟨Z3517,Z7182,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1853,(R Z5715 u106 106),Z1853,Z1853⟩,⟨(R u56 Z2677 56),Z6600,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7372,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4168 u20 20) u84 84),(R Z7525 u28 28),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5188 u20 20) u84 84),Z917,Z917⟩,⟨Z1885,(R Z5770 u106 106),Z1885,Z1885⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6652,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4391,(R Z7691 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5361 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2024 u111 111),Z6022,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2961 121),(R Z6847 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,Z7770,(R u1 Z398 1)⟩,⟨(R Z1603 u127 127),(R (R Z5465 u91 91) u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2308,(R Z6254 u28 28),Z2308,Z2308⟩,⟨Z3317,Z7018,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u43 Z1773 43),Z5625,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6482 u85 85) u111 111),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3649,(R (R Z7254 u28 28) u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R Z7588 u28 28),(R u65 Z31 65)⟩,⟨Z1076,Z5239,Z1076,Z1076⟩,⟨Z1922,(R Z5827 u127 127),Z1922,Z1922⟩,⟨(R u126 Z2818 126),Z6688,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4488,Z7714,Z293⟩,⟨Z1352,(R Z5392 u90 90),Z1352,Z1352⟩,⟨(R Z2081 u120 120),Z6074,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z6867,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4915 u20 20) u84 84),Z7803,(R Z462 u12 12)⟩,⟨(R u80 Z1651 80),(R Z5495 u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2388 126),Z6358,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7101,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5116 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z5655,Z1820,Z1820⟩,⟨Z2614,(R Z6524 u111 111),Z2614,Z2614⟩,⟨Z3825,Z7279,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4252 u127 127),Z7616,(R u65 Z64 65)⟩,⟨(R Z1125 u85 85),(R Z5297 u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1957,(R Z5859 u127 127),Z1957,Z1957⟩,⟨(R Z2874 u120 120),(R Z6745 u111 111),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4560 u106 106),(R Z7735 u28 28),(R u71 Z321 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5420 u91 91),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6128,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3121,(R Z6920 u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5037,Z7828,(R u80 (R u76 Z583 76) 80)⟩,⟨(R u65 Z1700 65),(R Z5520 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨Z3443,Z7152,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨Z2660,(R Z6568 u28 28),Z2660,Z2660⟩,⟨Z4079,(R Z7338 u85 85),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4315 u91 91),(R Z7654 u85 85),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5339 u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z5990 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6823 u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4644,(R Z7752 u28 28),(R u7 Z340 7)⟩,⟨Z1553,(R Z5441 u91 91),Z1553,Z1553⟩,⟨(R u43 Z2243 43),(R Z6194 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3207 126),(R (R Z6979 u85 85) u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z623,(R (R (R Z5075 u20 20) u84 84) u90 90),Z623,Z623⟩,⟨Z1741,Z5587,Z1741,Z1741⟩,⟨(R u57 Z2518 57),Z6442,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7211,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5167 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z5730,Z1857,Z1857⟩,⟨Z2694,Z6612,Z2694,Z2694⟩,⟨(R (R (R Z4130 u20 20) u84 84) u91 91),Z7384,(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4176 u20 20) u84 84),(R Z7530 u28 28),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z5196 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R Z5777 u106 106),Z1895,Z1895⟩,⟨Z2748,Z6660,Z2748,Z2748⟩⟩,⟨⟨Z263,(R Z4418 u127 127),(R Z7695 u28 28),Z263⟩,⟨(R u57 Z1242 57),(R Z5366 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2042 56),Z6036,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6851,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4708 u127 127),Z7778,(R u65 Z422 65)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R Z5469 u91 91) u106 106),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6268,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3322,(R Z7024 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z683,(R (R (R Z5098 u20 20) u84 84) u91 91),Z683,Z683⟩,⟨(R u43 Z1782 43),Z5632,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2589,(R Z6492 u85 85),Z2589,Z2589⟩,⟨Z3668,Z7259,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R Z4215 u106 106),(R Z7592 u28 28),Z35⟩,⟨Z1088,(R Z5267 u127 127),Z1088,Z1088⟩,⟨Z1928,(R Z5834 u127 127),Z1928,Z1928⟩,⟨(R u56 Z2828 56),Z6698,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z297,(R Z4510 u127 127),Z7718,Z297⟩,⟨Z1359,(R Z5398 u90 90),Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z6082,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6873,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,Z4935,Z7810,Z493⟩,⟨(R u1 Z1663 1),(R Z5504 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z6374,Z2404,Z2404⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5121 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1824,(R Z5664 u106 106),Z1824,Z1824⟩,⟨Z2625,(R Z6534 u28 28),Z2625,Z2625⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7287 u111 111),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4266 u90 90),Z7621,(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5314 u90 90) u91 91),Z1129,Z1129⟩,⟨Z1963,(R Z5871 u127 127),Z1963,Z1963⟩,⟨(R u56 Z2884 56),Z6758,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4564 u106 106),(R Z7739 u28 28),(R u71 Z326 71)⟩,⟨(R Z1494 u85 85),(R Z5426 u91 91),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u43 Z2195 43),Z6142,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6950,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5060 u20 20) u84 84),Z7844,(R u80 (R u76 Z589 76) 80)⟩,⟨Z1712,(R Z5541 u127 127),Z1712,Z1712⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6416,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3489,Z7158,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5143 u20 20) u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1845,(R Z5701 u127 127),Z1845,Z1845⟩,⟨Z2664,Z6576,Z2664,Z2664⟩,⟨Z4092,(R Z7354 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4338 u91 91),(R Z7661 u85 85),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),(R Z5344 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6833,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4652,(R (R Z7756 u28 28) u111 111),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1566,(R Z5447 u91 91),Z1566,Z1566⟩,⟨(R u43 Z2248 43),Z6206,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3228,Z6988,Z3228,Z3228⟩⟩,⟨⟨Z631,(R (R (R Z5080 u20 20) u84 84) u90 90),Z631,Z631⟩,⟨Z1754,(R Z5597 u127 127),Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R Z6450 u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7232 u85 85),Z3550,Z3550⟩⟩,⟨⟨Z881,(R (R Z5172 u20 20) u84 84),Z881,Z881⟩,⟨Z1861,(R Z5742 u127 127),Z1861,Z1861⟩,⟨(R Z2713 u120 120),Z6622,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7495,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7546,(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5204 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1902,(R (R Z5785 u106 106) u127 127),Z1902,Z1902⟩,⟨(R Z2769 u85 85),Z6670,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z269,Z4437,(R Z7702 u111 111),Z269⟩,⟨(R u57 Z1254 57),(R (R Z5372 u90 90) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2057,Z6052,Z2057,Z2057⟩,⟨(R u57 Z3020 57),Z6858,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4720 u127 127),Z7785,(R u65 Z431 65)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5484 u91 91),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2342 u111 111),Z6280,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3328,Z7033,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1797,(R Z5637 u127 127),Z1797,Z1797⟩,⟨Z2602,Z6506,Z2602,Z2602⟩,⟨Z3729,Z7266,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4230,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5276 u106 106) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1947 u54 54) u166 166),Z5843,(R (R Z1947 u54 54) u166 166),(R (R Z1947 u54 54) u166 166)⟩,⟨Z2839,Z6710,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z305 7),Z4527,Z7723,(R u7 Z305 7)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5407 u90 90) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6094,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3103,(R Z6878 u111 111),Z3103,Z3103⟩⟩,⟨⟨(R u76 Z574 76),(R Z4960 u91 91),Z7814,(R u76 Z574 76)⟩,⟨(R u1 Z1677 1),Z5510,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2409,Z6384,Z2409,Z2409⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R (R Z5671 u106 106) u127 127),Z1828,Z1828⟩,⟨(R Z2634 u179 179),(R Z6546 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R (R Z4051 u20 20) u84 84),Z7314,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4272 u90 90),(R Z7634 u85 85),Z88⟩,⟨(R u7 Z1139 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z5964,Z1969,Z1969⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),Z6773,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4584 u106 106),(R Z7743 u28 28),(R u71 Z330 71)⟩,⟨(R Z1498 u85 85),(R Z5431 u91 91),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u43 Z2200 43),Z6162,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3199 126),Z6965,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5066 u20 20) u84 84),(R Z7850 u111 111),(R u76 Z596 76)⟩,⟨Z1723,Z5562,Z1723,Z1723⟩,⟨(R u80 Z2498 80),Z6424,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3501,(R Z7164 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,(R Z5709 u106 106),Z1849,Z1849⟩,⟨Z2668,Z6588,Z2668,Z2668⟩,⟨Z4108,(R (R Z7359 u28 28) u111 111),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4344 u91 91),(R Z7669 u85 85),(R u76 Z185 76)⟩,⟨(R u56 Z1198 56),(R Z5348 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z6839 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4660,(R Z7762 u28 28),(R u71 Z366 71)⟩,⟨Z1577,(R (R Z5454 u91 91) u106 106),Z1577,Z1577⟩,⟨Z2256,Z6218,Z2256,Z2256⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z6995 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z647,(R (R (R Z5084 u20 20) u84 84) u90 90),Z647,Z647⟩,⟨Z1761,Z5602,Z1761,Z1761⟩,⟨(R u121 Z2544 121),(R Z6460 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3611,Z7244,Z3611,Z3611⟩⟩,⟨⟨Z897,(R (R (R Z5177 u20 20) u84 84) u127 127),Z897,Z897⟩,⟨Z1865,(R Z5749 u127 127),Z1865,Z1865⟩,⟨(R (R Z2717 u84 84) u120 120),Z6632,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z4148 u20 20) u84 84),(R Z7512 u28 28),(R (R Z4148 u20 20) u84 84),(R (R Z4148 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4162 u20 20) u84 84),(R Z7522 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5183 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1870,(R Z5766 u106 106),Z1870,Z1870⟩,⟨Z2735,(R Z6644 u111 111),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4379,(R Z7688 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5355 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),Z6016,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),(R Z6844 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R Z4671 u127 127),(R (R Z7767 u28 28) u111 111),Z387⟩,⟨(R Z1600 u91 91),(R Z5460 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u76 Z2288 76),Z6244,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3303 126),Z7010,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,(R (R (R Z5090 u20 20) u84 84) u91 91),Z657,Z657⟩,⟨Z1766,(R Z5612 u106 106),Z1766,Z1766⟩,⟨Z2560,(R Z6472 u85 85),Z2560,Z2560⟩,⟨Z3642,(R Z7251 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4196 u91 91),(R Z7572 u85 85),(R u65 Z28 65)⟩,⟨Z1046,(R Z5216 u91 91),Z1046,Z1046⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨(R u126 Z2807 126),Z6682,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z290,Z4455,Z7707,Z290⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5380 u90 90) u106 106),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2078,(R Z6062 u28 28),Z2078,Z2078⟩,⟨(R u57 Z3031 57),Z6864,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,(R (R Z4908 u20 20) u84 84),Z7799,Z459⟩,⟨(R u80 Z1644 80),(R Z5492 u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2377 126),Z6352,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,Z7062,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5113 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R Z5649 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2611,Z6516,Z2611,Z2611⟩,⟨Z3818,Z7274,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,Z7612,(R u1 Z45 1)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z1952,Z5853,Z1952,Z1952⟩,⟨Z2864,(R Z6738 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),Z4548,Z7729,(R u71 Z318 71)⟩,⟨Z1459,(R (R Z5417 u90 90) u127 127),Z1459,Z1459⟩,⟨(R (R Z2131 u106 106) u107 107),Z6120,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3118,Z6910,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4986,(R Z7824 u111 111),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1694 65),Z5516,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2417,Z6398,Z2417,Z2417⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5133 u20 20) u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1833,Z5689,Z1833,Z1833⟩,⟨Z2647,(R (R Z6560 u28 28) u111 111),Z2647,Z2647⟩,⟨Z4067,(R (R Z7333 u28 28) u85 85),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4308 u90 90),(R (R Z7647 u28 28) u85 85),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5334 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,(R Z5984 u85 85),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6811,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4636,(R Z7749 u28 28),(R u7 Z335 7)⟩,⟨(R u126 Z1541 126),(R Z5437 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2209 43),(R Z6188 u85 85),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u126 Z3204 126),(R Z6975 u85 85),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,(R (R (R Z5072 u20 20) u84 84) u127 127),Z615,Z615⟩,⟨Z1735,(R Z5580 u127 127),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6434,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7203 u85 85),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1854,(R (R Z5716 u106 106) u127 127),Z1854,Z1854⟩,⟨(R u56 Z2678 56),Z6602,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),Z7377,(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4170 u20 20) u84 84),(R Z7526 u28 28),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5189 u20 20) u84 84) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z5772 u106 106),Z1888,Z1888⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6654,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R Z7692 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5362 u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2030,Z6024,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6848,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4691 u127 127),Z7771,(R u1 Z404 1)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5466 u91 91) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2310,(R Z6256 u28 28),Z2310,Z2310⟩,⟨Z3318,(R Z7019 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u43 Z1776 43),Z5627,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6484 u85 85) u111 111),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3651,(R Z7255 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,(R Z7589 u28 28),(R u65 Z32 65)⟩,⟨Z1077,Z5243,Z1077,Z1077⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨Z2825,(R Z6690 u111 111),Z2825,Z2825⟩⟩,⟨⟨Z294,Z4496,(R Z7715 u111 111),Z294⟩,⟨Z1353,(R Z5393 u90 90),Z1353,Z1353⟩,⟨(R Z2082 u120 120),Z6076,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6869,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4916 u20 20) u84 84),Z7804,(R u76 Z467 76)⟩,⟨(R u80 Z1652 80),(R (R Z5498 u91 91) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2390 126),(R Z6362 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z7109 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z5656,Z1821,Z1821⟩,⟨Z2619,Z6526,Z2619,Z2619⟩,⟨Z3854,(R Z7280 u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4259 u90 90),Z7618,(R u65 Z65 65)⟩,⟨(R Z1126 u85 85),(R Z5302 u127 127),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6754 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4561 u106 106),(R Z7736 u28 28),(R u71 Z322 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5423 u91 91),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6130 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3123,Z6921,Z3123,Z3123⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5050 u127 127),(R Z7830 u111 111),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1701 65),Z5524,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6408,Z2459,Z2459⟩,⟨Z3445,Z7153,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5140 u20 20) u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨Z2661,Z6570,Z2661,Z2661⟩,⟨Z4080,Z7344,Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u91 91),(R Z7655 u85 85),Z141⟩,⟨(R u71 Z1165 71),(R Z5340 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5992 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6829 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4647 u127 127),(R Z7753 u28 28),(R u7 Z341 7)⟩,⟨Z1554,(R (R Z5442 u91 91) u127 127),Z1554,Z1554⟩,⟨(R u43 Z2244 43),(R Z6196 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3208 126),(R Z6981 u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z625,(R (R (R Z5076 u20 20) u84 84) u90 90),Z625,Z625⟩,⟨Z1744,(R Z5588 u106 106),Z1744,Z1744⟩,⟨(R u57 Z2521 57),Z6444,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3525,(R Z7217 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5168 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z5731 u127 127),Z1858,Z1858⟩,⟨Z2695,Z6614,Z2695,Z2695⟩,⟨(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7489 u85 85),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4182 u20 20) u84 84),Z7533,(R u65 Z20 65)⟩,⟨Z943,(R (R Z5198 u90 90) u106 106),Z943,Z943⟩,⟨Z1897,(R Z5779 u106 106),Z1897,Z1897⟩,⟨Z2757,(R Z6662 u111 111),Z2757,Z2757⟩⟩,⟨⟨Z264,(R Z4419 u127 127),(R Z7696 u28 28),Z264⟩,⟨(R u57 Z1245 57),(R Z5368 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2044 56),Z6040,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6852,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4716,(R Z7779 u111 111),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5472 u91 91) u106 106) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6270,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3323,Z7026,Z3323,Z3323⟩⟩,⟨⟨Z687,(R (R (R Z5100 u20 20) u84 84) u91 91),Z687,Z687⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨Z2590,(R Z6494 u28 28),Z2590,Z2590⟩,⟨Z3689,Z7261,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4216 u106 106),(R Z7593 u28 28),(R u1 Z36 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5270 u106 106),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R Z5837 u127 127),Z1931,Z1931⟩,⟨(R u56 Z2829 56),Z6700,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z298,(R Z4516 u106 106),Z7719,Z298⟩,⟨Z1360,(R Z5399 u90 90),Z1360,Z1360⟩,⟨(R u57 Z2091 57),Z6084,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6874,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4946 u90 90),Z7811,(R Z514 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5505 u91 91) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2405,Z6378,Z2405,Z2405⟩,⟨Z3385,(R Z7128 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5122 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1825,(R Z5665 u106 106),Z1825,Z1825⟩,⟨Z2629,(R Z6536 u28 28),Z2629,Z2629⟩,⟨(R Z3914 u91 91),Z7288,(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4267 u90 90),Z7623,(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z5954,Z1965,Z1965⟩,⟨(R u56 Z2885 56),Z6760,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4572 u106 106),(R Z7740 u28 28),(R u71 Z327 71)⟩,⟨(R Z1495 u85 85),(R Z5427 u91 91),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u43 Z2196 43),Z6144,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3195 126),(R Z6959 u85 85),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5062 u20 20) u84 84),(R Z7847 u111 111),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1713,(R (R Z5550 u106 106) u127 127),Z1713,Z1713⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6418,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3495,Z7159,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5144 u20 20) u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1846,Z5703,Z1846,Z1846⟩,⟨Z2665,Z6578,Z2665,Z2665⟩,⟨Z4095,(R Z7355 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4340 u91 91),(R Z7662 u85 85),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1177 u85 85),(R Z5345 u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u7 Z1992 7),Z6000,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6834,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4654,(R Z7759 u28 28),(R u71 Z363 71)⟩,⟨Z1571,(R Z5449 u91 91),Z1571,Z1571⟩,⟨(R u43 Z2250 43),Z6208,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3229,Z6991,Z3229,Z3229⟩⟩,⟨⟨Z632,(R (R (R Z5081 u20 20) u84 84) u90 90),Z632,Z632⟩,⟨Z1757,(R Z5598 u106 106),Z1757,Z1757⟩,⟨(R u121 Z2538 121),(R Z6452 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3608,(R Z7238 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z882,(R (R Z5173 u20 20) u84 84),Z882,Z882⟩,⟨Z1862,Z5745,Z1862,Z1862⟩,⟨(R (R Z2714 u84 84) u120 120),Z6626,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7503 u85 85),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7547,(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5206 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1903,(R (R Z5788 u106 106) u127 127),Z1903,Z1903⟩,⟨(R Z2770 u85 85),Z6672,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z270,Z4439,Z7703,Z270⟩,⟨(R u121 Z1279 121),(R (R Z5374 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,(R Z6054 u85 85),Z2061,Z2061⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6859,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z436,(R Z4732 u127 127),Z7787,Z436⟩,⟨Z1637,(R Z5486 u91 91),Z1637,Z1637⟩,⟨(R Z2344 u111 111),(R Z6284 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3351,Z7045,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5107 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1813 u107 107),Z5639,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2605,Z6508,Z2605,Z2605⟩,⟨Z3754,Z7267,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,Z7599,(R u1 Z40 1)⟩,⟨Z1114,Z5285,Z1114,Z1114⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5846 u127 127),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2840,Z6712,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z314 7),Z4528,Z7725,(R u7 Z314 7)⟩,⟨(R u76 Z1439 76),(R Z5408 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2100 57),Z6098,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3106,Z6879,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z575 76),(R Z4961 u91 91),Z7819,(R u76 Z575 76)⟩,⟨(R u1 Z1678 1),(R Z5511 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2411,Z6386,Z2411,Z2411⟩,⟨Z3412,(R Z7133 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5127 u20 20) u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1829,Z5680,Z1829,Z1829⟩,⟨Z2642,(R Z6548 u28 28),Z2642,Z2642⟩,⟨(R (R Z4052 u20 20) u84 84),Z7318,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4275 u90 90) u106 106),(R Z7637 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z5968,Z1971,Z1971⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z6774,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4587 u106 106) u127 127),(R Z7744 u28 28),(R u71 Z331 71)⟩,⟨(R Z1499 u85 85),(R Z5432 u91 91),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u43 Z2202 43),Z6164,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3200 126),Z6967,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,(R (R Z5067 u20 20) u84 84),Z599,Z599⟩,⟨Z1724,(R Z5565 u127 127),Z1724,Z1724⟩,⟨(R u80 Z2499 80),Z6426,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3503,(R Z7167 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,(R Z5710 u106 106),Z1850,Z1850⟩,⟨Z2669,(R Z6592 u111 111),Z2669,Z2669⟩,⟨Z4116,Z7364,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4352 u91 91),(R Z7673 u85 85),(R Z190 u84 84)⟩,⟨(R Z1203 u20 20),(R Z5350 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6840 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4665,(R (R Z7763 u28 28) u111 111),(R u71 Z367 71)⟩,⟨Z1578,(R Z5456 u91 91),Z1578,Z1578⟩,⟨Z2259,(R Z6222 u111 111),Z2259,Z2259⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6996 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z649,(R (R (R Z5086 u20 20) u84 84) u90 90),Z649,Z649⟩,⟨(R Z1762 u106 106),Z5603,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2547 121),(R Z6464 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7245 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z909,(R (R Z5178 u20 20) u84 84),Z909,Z909⟩,⟨Z1866,(R Z5752 u127 127),Z1866,Z1866⟩,⟨(R (R Z2718 u84 84) u120 120),Z6634,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R (R Z4150 u20 20) u84 84) u106 106),Z7513,(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4164 u20 20) u84 84),(R Z7523 u28 28),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R Z5185 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R (R Z5767 u106 106) u127 127),Z1871,Z1871⟩,⟨Z2738,Z6646,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4380,(R Z7689 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5356 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),(R Z6018 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4672 u127 127),(R Z7768 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5462 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6248 u85 85),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z7016,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1768,(R Z5613 u106 106),Z1768,Z1768⟩,⟨Z2564,(R Z6476 u85 85),Z2564,Z2564⟩,⟨Z3644,(R Z7252 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4199,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨Z1047,(R Z5217 u91 91),Z1047,Z1047⟩,⟨Z1920,(R Z5822 u127 127),Z1920,Z1920⟩,⟨(R u126 Z2815 126),Z6684,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R Z4466 u127 127),Z7708,Z291⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2079 u120 120),(R Z6064 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3033 57),Z6865,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,(R (R Z4909 u20 20) u84 84),(R Z7800 u111 111),Z460⟩,⟨(R u80 Z1646 80),(R (R Z5493 u91 91) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2382 126),(R Z6354 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z7089,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z5652 u127 127),Z1818,Z1818⟩,⟨Z2612,Z6518,Z2612,Z2612⟩,⟨Z3823,Z7276,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4250 u127 127),Z7613,(R u65 Z62 65)⟩,⟨(R Z1123 u85 85),Z5294,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1953,Z5855,Z1953,Z1953⟩,⟨(R (R Z2872 u120 120) u127 127),Z6742,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4551 u127 127),(R Z7733 u28 28),(R u71 Z319 71)⟩,⟨Z1461,(R Z5418 u91 91),Z1461,Z1461⟩,⟨Z2151,(R Z6122 u85 85),Z2151,Z2151⟩,⟨Z3119,Z6911,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z580 76),(R Z4990 u127 127),Z7825,(R u76 Z580 76)⟩,⟨(R u65 Z1695 65),Z5517,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u43 Z2420 43),Z6400,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3428,Z7146,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5136 u20 20) u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1834,Z5691,Z1834,Z1834⟩,⟨Z2649,(R Z6562 u28 28),Z2649,Z2649⟩,⟨Z4075,(R Z7334 u85 85),Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4311 u90 90) u127 127),(R (R (R Z7649 u28 28) u85 85) u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5335 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6812,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4641,(R Z7750 u28 28),(R u7 Z337 7)⟩,⟨(R u126 Z1542 126),(R Z5438 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6190,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨(R u126 Z3205 126),(R Z6976 u85 85),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z620,Z620⟩,⟨Z1736,(R Z5583 u127 127),Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6436,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7208,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1855,Z5727,Z1855,Z1855⟩,⟨(R u56 Z2683 56),Z6604,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),Z7379,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4171 u20 20) u84 84),(R Z7527 u28 28),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R (R Z5773 u106 106) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6656,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,Z4407,(R Z7693 u28 28),Z247⟩,⟨Z1235,(R (R Z5363 u90 90) u106 106),Z1235,Z1235⟩,⟨(R u56 Z2036 56),Z6026,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2963 121),Z6849,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4704,Z7772,(R u1 Z405 1)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5467 u91 91) u106 106),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2313,Z6260,Z2313,Z2313⟩,⟨Z3319,Z7022,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1777,Z5628,Z1777,Z1777⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6486 u85 85),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3661,(R Z7256 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R Z7590 u28 28),(R u65 Z33 65)⟩,⟨Z1079,Z5247,Z1079,Z1079⟩,⟨Z1924,(R Z5831 u127 127),Z1924,Z1924⟩,⟨(R u56 Z2826 56),(R Z6692 u111 111),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z295,Z4506,Z7716,Z295⟩,⟨Z1355,(R Z5395 u90 90),Z1355,Z1355⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨Z3071,Z6870,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4919 u20 20) u84 84),Z7808,(R u76 Z477 76)⟩,⟨Z1654,(R Z5499 u91 91),Z1654,Z1654⟩,⟨(R u126 Z2394 126),Z6368,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,(R Z7112 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5119 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨Z2620,Z6530,Z2620,Z2620⟩,⟨Z3866,Z7283,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4263 u90 90),Z7619,(R u65 Z66 65)⟩,⟨(R Z1127 u85 85),(R Z5306 u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1961,(R Z5865 u127 127),Z1961,Z1961⟩,⟨(R (R Z2876 u120 120) u127 127),Z6756,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4562 u106 106),(R Z7737 u28 28),(R u71 Z324 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5424 u91 91),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6132 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z7837 u111 111),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1703 65),Z5527,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6410 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3446,Z7154,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5141 u20 20) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1838,Z5698,Z1838,Z1838⟩,⟨Z2662,Z6572,Z2662,Z2662⟩,⟨(R Z4083 u106 106),Z7347,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4328 u91 91),(R (R Z7657 u85 85) u111 111),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1172 71),(R Z5341 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5994,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4648 u127 127),(R Z7754 u28 28),(R u7 Z344 7)⟩,⟨Z1557,(R Z5443 u91 91),Z1557,Z1557⟩,⟨(R u43 Z2245 43),Z6200,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3209 126),Z6983,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z628,(R (R (R Z5077 u20 20) u84 84) u90 90),Z628,Z628⟩,⟨Z1750,Z5590,Z1750,Z1750⟩,⟨(R u57 Z2524 57),Z6446,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,Z7221,Z3545,Z3545⟩⟩,⟨⟨Z864,(R (R Z5170 u20 20) u84 84),Z864,Z864⟩,⟨Z1859,Z5736,Z1859,Z1859⟩,⟨Z2700,(R Z6618 u111 111),Z2700,Z2700⟩,⟨(R (R Z4136 u20 20) u84 84),(R Z7491 u28 28),(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4183 u20 20) u84 84),Z7534,(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5200 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1898,(R (R Z5782 u106 106) u127 127),Z1898,Z1898⟩,⟨Z2766,(R Z6664 u111 111),Z2766,Z2766⟩⟩,⟨⟨Z267,(R Z4420 u127 127),Z7699,Z267⟩,⟨(R u57 Z1248 57),(R Z5369 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2047 56),Z6046,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,Z6856,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4718 u127 127),Z7782,(R u65 Z427 65)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5481 u91 91),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6272,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3325,Z7027,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1792,Z5634,Z1792,Z1792⟩,⟨Z2596,Z6500,Z2596,Z2596⟩,⟨Z3691,(R Z7262 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,(R (R Z7594 u28 28) u111 111),(R u1 Z37 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5273 u106 106),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R u56 Z2830 56),(R Z6702 u111 111),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4523,(R Z7720 u111 111),(R u7 Z302 7)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5401 u90 90),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2093 57),Z6086,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6875 u111 111),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4952 u91 91),(R Z7812 u111 111),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5508 u91 91) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u43 Z2407 43),Z6380,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3386,(R Z7130 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5123 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,(R Z5668 u106 106),Z1826,Z1826⟩,⟨Z2630,(R Z6538 u28 28),Z2630,Z2630⟩,⟨(R Z3915 u91 91),(R Z7308 u85 85),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4268 u90 90),(R Z7627 u111 111),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5316 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,Z5956,Z1966,Z1966⟩,⟨(R u56 Z2888 56),(R Z6761 u111 111),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4575 u106 106),(R Z7741 u28 28),(R u71 Z328 71)⟩,⟨Z1496,(R Z5429 u91 91),Z1496,Z1496⟩,⟨(R u43 Z2197 43),Z6148,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u126 Z3197 126),(R Z6961 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z5063 u20 20) u84 84) u106 106),Z7848,(R u80 (R u76 Z591 76) 80)⟩,⟨Z1717,Z5559,Z1717,Z1717⟩,⟨(R u80 Z2493 80),Z6420,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3498,(R Z7160 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5146 u20 20) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1847,(R Z5704 u127 127),Z1847,Z1847⟩,⟨Z2666,Z6580,Z2666,Z2666⟩,⟨Z4096,(R Z7356 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4342 u91 91),(R Z7663 u85 85),(R (R Z166 u12 12) u20 20)⟩,⟨Z1182,(R Z5346 u90 90),Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6835,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4658,(R (R Z7760 u28 28) u111 111),(R u71 Z364 71)⟩,⟨Z1572,(R Z5450 u91 91),Z1572,Z1572⟩,⟨Z2253,Z6212,Z2253,Z2253⟩,⟨Z3230,(R Z6993 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z635,(R (R (R Z5082 u20 20) u84 84) u90 90),Z635,Z635⟩,⟨(R Z1759 u106 106),Z5600,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2541 121),(R (R Z6454 u28 28) u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,Z7241,Z3609,Z3609⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5174 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1863,(R Z5746 u127 127),Z1863,Z1863⟩,⟨(R (R Z2715 u84 84) u120 120),Z6628,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R (R Z4144 u20 20) u84 84),(R Z7505 u85 85),(R (R Z4144 u20 20) u84 84),(R (R Z4144 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7548,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z5207 u90 90) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1905,Z5817,Z1905,Z1905⟩,⟨(R Z2771 u85 85),Z6676,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z271,Z4442,Z7704,Z271⟩,⟨(R u121 Z1280 121),(R (R Z5375 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R Z6056 u85 85),Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R Z6860 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R (R Z4904 u20 20) u84 84),(R Z7791 u111 111),Z440⟩,⟨(R u80 Z1638 80),(R (R Z5487 u91 91) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2345 u111 111),Z6286,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3352,Z7046,Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R Z5108 u20 20) u84 84),Z696,Z696⟩,⟨Z1814,(R Z5642 u127 127),Z1814,Z1814⟩,⟨Z2607,Z6510,Z2607,Z2607⟩,⟨Z3756,Z7268,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,Z7606,(R u1 Z41 1)⟩,⟨Z1116,Z5288,Z1116,Z1116⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5848,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2842,Z6725,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),Z4531,Z7726,(R u7 Z315 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5411 u90 90) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2102 57),Z6100,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3114,Z6880,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4965 u91 91) u127 127),Z7821,(R u76 Z576 76)⟩,⟨(R Z1680 u161 161),Z5513,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u43 Z2412 43),(R Z6390 u111 111),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3413,(R (R Z7134 u28 28) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1830,Z5683,Z1830,Z1830⟩,⟨Z2644,(R Z6550 u28 28),Z2644,Z2644⟩,⟨Z4056,(R Z7320 u85 85),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4286 u90 90),(R (R Z7643 u28 28) u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5323 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,Z5974,Z1972,Z1972⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),Z6795,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),Z4623,(R (R Z7745 u28 28) u111 111),(R u71 Z332 71)⟩,⟨(R u126 Z1530 126),(R (R Z5433 u91 91) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u43 Z2206 43),Z6168,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u126 Z3201 126),(R (R Z6972 u28 28) u85 85),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z602,(R (R Z5068 u20 20) u84 84),Z602,Z602⟩,⟨Z1726,(R Z5571 u127 127),Z1726,Z1726⟩,⟨(R u80 Z2500 80),Z6428,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3505,(R Z7176 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,(R Z5712 u106 106),Z1851,Z1851⟩,⟨(R u56 Z2671 56),Z6594,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R Z4120 u127 127),Z7368,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨Z194,(R Z4356 u91 91),(R Z7674 u85 85),Z194⟩,⟨Z1210,(R (R Z5351 u90 90) u127 127),Z1210,Z1210⟩,⟨(R u71 Z2007 71),Z6010,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R Z6841 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4667,(R Z7764 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1579,(R Z5457 u91 91),Z1579,Z1579⟩,⟨(R Z2268 u12 12),(R Z6224 u111 111),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6997 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z650,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z650,Z650⟩,⟨(R Z1763 u106 106),(R Z5607 u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2548 121),(R Z6466 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7247,Z3632,Z3632⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5179 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1867,(R Z5761 u106 106),Z1867,Z1867⟩,⟨Z2719,Z6636,Z2719,Z2719⟩,⟨(R (R (R Z4152 u20 20) u84 84) u106 106),Z7517,(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4166 u20 20) u84 84),(R Z7524 u28 28),(R u1 Z10 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R Z5768 u106 106),Z1879,Z1879⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6650,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4383 u106 106),(R Z7690 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u120 120),(R Z5359 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2022 71),(R Z6020 u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),(R Z6846 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4679,Z7769,(R u1 Z392 1)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5463 u91 91) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2295,Z6252,Z2295,Z2295⟩,⟨(R (R Z3315 u120 120) u127 127),Z7017,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1771,(R (R Z5616 u106 106) u127 127),Z1771,Z1771⟩,⟨Z2576,(R Z6480 u85 85),Z2576,Z2576⟩,⟨Z3645,(R Z7253 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4203,Z7582,(R u65 Z30 65)⟩,⟨Z1049,(R Z5218 u91 91),Z1049,Z1049⟩,⟨Z1921,Z5824,Z1921,Z1921⟩,⟨(R u126 Z2816 126),Z6686,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,Z4483,Z7712,Z292⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5390 u90 90),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2080 u120 120),Z6068,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6866 u111 111),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4914 u20 20) u84 84),Z7801,(R Z461 u12 12)⟩,⟨(R u80 Z1649 80),(R Z5494 u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2384 126),(R Z6356 u85 85),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5115 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R Z5653 u106 106),Z1819,Z1819⟩,⟨Z2613,Z6520,Z2613,Z2613⟩,⟨Z3824,Z7278,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4251 u127 127),Z7614,(R u65 Z63 65)⟩,⟨(R Z1124 u85 85),Z5296,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1954,(R Z5856 u127 127),Z1954,Z1954⟩,⟨(R (R Z2873 u120 120) u127 127),Z6743,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4559 u106 106),(R Z7734 u28 28),(R u71 Z320 71)⟩,⟨Z1464,(R Z5419 u91 91),Z1464,Z1464⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6124 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3120,Z6918,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z582 76),Z5029,(R Z7827 u111 111),(R u76 Z582 76)⟩,⟨(R u65 Z1698 65),Z5519,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2425,(R Z6404 u85 85),Z2425,Z2425⟩,⟨Z3441,(R Z7149 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1835,(R Z5692 u127 127),Z1835,Z1835⟩,⟨Z2658,(R Z6566 u28 28),Z2658,Z2658⟩,⟨Z4076,(R Z7337 u85 85),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4312 u90 90) u127 127),(R (R Z7650 u28 28) u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5338 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z5988,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z6821 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4643,(R (R Z7751 u28 28) u111 111),(R u7 Z338 7)⟩,⟨(R u126 Z1546 126),(R Z5439 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2242,Z6192,Z2242,Z2242⟩,⟨(R u126 Z3206 126),(R Z6978 u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z621,(R (R (R Z5074 u20 20) u84 84) u90 90),Z621,Z621⟩,⟨Z1738,(R Z5586 u127 127),Z1738,Z1738⟩,⟨(R u57 Z2515 57),(R Z6440 u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,Z7209,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5166 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,Z5728,Z1856,Z1856⟩,⟨(R Z2690 u20 20),Z6610,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7383,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4172 u20 20) u84 84),(R (R Z7528 u28 28) u111 111),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z5195 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R Z5775 u106 106),Z1894,Z1894⟩,⟨Z2746,Z6658,Z2746,Z2746⟩⟩,⟨⟨Z261,Z4408,(R (R Z7694 u28 28) u111 111),Z261⟩,⟨(R u57 Z1239 57),(R Z5365 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z6028,Z2041,Z2041⟩,⟨(R u121 Z2964 121),Z6850,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4707 u127 127),Z7776,(R u65 Z418 65)⟩,⟨Z1606,(R (R Z5468 u91 91) u106 106),Z1606,Z1606⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6264,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3321,Z7023,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u43 Z1779 43),(R Z5631 u127 127),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6488 u85 85),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3663,Z7258,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4214 u106 106),(R Z7591 u28 28),(R u65 Z34 65)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨Z1925,Z5833,Z1925,Z1925⟩,⟨(R u56 Z2827 56),Z6694,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z296,Z4508,Z7717,Z296⟩,⟨Z1358,(R (R Z5396 u90 90) u127 127),Z1358,Z1358⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6080,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6871 u111 111),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4920 u20 20) u84 84) u127 127),(R Z7809 u111 111),(R (R Z491 u90 90) u106 106)⟩,⟨Z1659,(R (R Z5502 u91 91) u127 127),Z1659,Z1659⟩,⟨(R u43 Z2402 43),Z6370,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3382,(R Z7114 u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5120 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1823,(R Z5662 u127 127),Z1823,Z1823⟩,⟨Z2623,Z6532,Z2623,Z2623⟩,⟨Z3868,Z7285,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4264 u90 90),(R Z7620 u111 111),(R u65 Z67 65)⟩,⟨Z1128,(R Z5309 u127 127),Z1128,Z1128⟩,⟨Z1962,(R Z5868 u127 127),Z1962,Z1962⟩,⟨(R Z2877 u127 127),Z6757,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4563 u106 106),(R (R Z7738 u28 28) u111 111),(R u71 Z325 71)⟩,⟨Z1476,(R Z5425 u91 91),Z1476,Z1476⟩,⟨(R u43 Z2194 43),Z6136,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6926,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z7843 u111 111),(R u76 Z588 76)⟩,⟨(R u65 Z1704 65),(R Z5531 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6412 u28 28),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3447,(R Z7155 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5142 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1839 u164 164),Z5700,(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2663,Z6574,Z2663,Z2663⟩,⟨(R Z4084 u106 106),(R Z7353 u28 28),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4332 u91 91) u106 106),(R Z7659 u85 85),(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z5996,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6832,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z361 71),Z4651,(R Z7755 u28 28),(R u71 Z361 71)⟩,⟨Z1560,(R Z5446 u91 91),Z1560,Z1560⟩,⟨(R u43 Z2247 43),Z6204,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3210 126),Z6986,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z629,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z629,Z629⟩,⟨Z1751,Z5594,Z1751,Z1751⟩,⟨(R u57 Z2525 57),Z6448,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3547,Z7223,Z3547,Z3547⟩⟩,⟨⟨Z869,(R (R (R Z5171 u20 20) u84 84) u127 127),Z869,Z869⟩,⟨Z1860,(R Z5737 u127 127),Z1860,Z1860⟩,⟨Z2706,(R Z6620 u111 111),Z2706,Z2706⟩,⟨(R (R Z4139 u20 20) u84 84),Z7494,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4184 u20 20) u84 84),Z7540,(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5201 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,(R Z5784 u106 106),Z1900,Z1900⟩,⟨(R Z2767 u85 85),Z6666,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z268,(R Z4430 u106 106),Z7700,Z268⟩,⟨(R u57 Z1253 57),(R Z5371 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2052,Z6048,Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z6857,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4719 u127 127),(R Z7784 u111 111),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z5483 u91 91),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2339,Z6276,Z2339,Z2339⟩,⟨Z3326,(R Z7031 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5102 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1794,Z5636,Z1794,Z1794⟩,⟨Z2598,Z6502,Z2598,Z2598⟩,⟨Z3696,Z7265,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,(R Z7595 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5275 u106 106),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5842 u127 127),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2836,(R Z6708 u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),Z4524,Z7722,(R u7 Z304 7)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5402 u90 90) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6092 u111 111),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3102,Z6876,Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4953 u91 91),Z7813,(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1675 1),Z5509,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u43 Z2408 43),Z6382,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3388,(R Z7131 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5125 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,(R Z5670 u106 106),Z1827,Z1827⟩,⟨Z2632,(R Z6542 u28 28),Z2632,Z2632⟩,⟨(R (R Z4050 u20 20) u84 84),Z7309,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4271 u90 90),(R (R Z7633 u28 28) u85 85),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,Z5960,Z1968,Z1968⟩,⟨(R u56 Z2897 56),Z6771,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4576 u106 106),(R Z7742 u28 28),(R u71 Z329 71)⟩,⟨(R Z1497 u85 85),(R (R Z5430 u91 91) u127 127),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u43 Z2198 43),Z6152,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3198 126),Z6964,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5065 u20 20) u84 84),(R Z7849 u111 111),(R u76 Z592 76)⟩,⟨Z1718,Z5561,Z1718,Z1718⟩,⟨(R u80 Z2495 80),Z6422,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩,⟨⟨Z811,(R (R (R Z5147 u20 20) u84 84) u127 127),Z811,Z811⟩,⟨Z1848,(R Z5707 u127 127),Z1848,Z1848⟩,⟨(R u56 Z2667 56),Z6584,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z4104,(R Z7357 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4343 u91 91),(R Z7667 u85 85),(R u76 Z182 76)⟩,⟨(R u56 Z1197 56),(R Z5347 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6837,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4659,(R Z7761 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1574,(R (R Z5453 u91 91) u127 127),Z1574,Z1574⟩,⟨Z2254,Z6216,Z2254,Z2254⟩,⟨Z3231,(R Z6994 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z646,(R (R (R Z5083 u20 20) u84 84) u90 90),Z646,Z646⟩,⟨(R Z1760 u106 106),Z5601,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2542 121),(R (R Z6456 u28 28) u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z7242,Z3610,Z3610⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5176 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1864,Z5748,Z1864,Z1864⟩,⟨(R Z2716 u84 84),Z6630,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R (R Z4147 u20 20) u84 84),(R Z7506 u85 85),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4191 u90 90),(R Z7561 u111 111),(R u65 Z26 65)⟩,⟨Z1032,(R Z5214 u91 91),Z1032,Z1032⟩,⟨Z1911,Z5818,Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z6678 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z287,Z4443,Z7705,Z287⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5377 u90 90) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2069,Z6058,Z2069,Z2069⟩,⟨(R u57 Z3029 57),Z6861,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z446,(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7794 u111 111),Z446⟩,⟨(R u80 Z1640 80),(R Z5488 u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2346,Z6292,Z2346,Z2346⟩,⟨Z3353,Z7047,Z3353,Z3353⟩⟩,⟨⟨Z703,(R (R Z5110 u20 20) u84 84),Z703,Z703⟩,⟨(R Z1815 u107 107),Z5643,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2608,Z6512,Z2608,Z2608⟩,⟨Z3795,Z7272,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4239,Z7607,(R u1 Z42 1)⟩,⟨Z1118,Z5290,Z1118,Z1118⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5849 u127 127),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2851,Z6726,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z316 7),Z4539,(R Z7727 u111 111),(R u7 Z316 7)⟩,⟨Z1447,(R Z5413 u90 90),Z1447,Z1447⟩,⟨(R u121 Z2126 121),Z6104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3115,Z6895,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4966,Z7822,(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1689 65),Z5514,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u43 Z2413 43),(R Z6392 u111 111),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3422,(R Z7136 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5131 u20 20) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1831,Z5685,Z1831,Z1831⟩,⟨Z2645,(R Z6554 u28 28),Z2645,Z2645⟩,⟨(R Z4060 u90 90),(R Z7322 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4288 u90 90),(R (R Z7645 u28 28) u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,Z5978,Z1973,Z1973⟩,⟨(R (R (R u56 Z2903 56) u64 64) u184 184),(R Z6808 u28 28),(R (R (R u56 Z2903 56) u64 64) u184 184),(R (R (R u56 Z2903 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z333 71),Z4624,(R Z7747 u28 28),(R u71 Z333 71)⟩,⟨(R u126 Z1535 126),(R Z5435 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2207 43),Z6172,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3202 126),(R Z6973 u85 85),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,(R (R Z5069 u20 20) u84 84),Z609,Z609⟩,⟨Z1729,(R Z5576 u127 127),Z1729,Z1729⟩,⟨(R Z2501 u111 111),Z6430,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3506,(R Z7178 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1852,(R Z5713 u106 106),Z1852,Z1852⟩,⟨(R u56 Z2672 56),Z6596,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R (R Z4123 u20 20) u84 84),Z7371,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4368 u91 91) u127 127),(R (R Z7675 u85 85) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R Z5352 u90 90),Z1222,Z1222⟩,⟨(R u71 Z2010 71),Z6012,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z6842 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4668,(R Z7765 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1581,(R Z5458 u91 91),Z1581,Z1581⟩,⟨Z2285,Z6226,Z2285,Z2285⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7000 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z651,(R (R (R Z5088 u20 20) u84 84) u91 91),Z651,Z651⟩,⟨(R Z1764 u106 106),(R Z5609 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2550 121),(R Z6468 u85 85),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,(R Z7248 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5181 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1868,(R Z5763 u106 106),Z1868,Z1868⟩,⟨Z2731,Z6638,Z2731,Z2731⟩,⟨(R (R Z4159 u20 20) u84 84),Z7518,(R (R Z4159 u20 20) u84 84),(R (R Z4159 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32581 ok32581)
