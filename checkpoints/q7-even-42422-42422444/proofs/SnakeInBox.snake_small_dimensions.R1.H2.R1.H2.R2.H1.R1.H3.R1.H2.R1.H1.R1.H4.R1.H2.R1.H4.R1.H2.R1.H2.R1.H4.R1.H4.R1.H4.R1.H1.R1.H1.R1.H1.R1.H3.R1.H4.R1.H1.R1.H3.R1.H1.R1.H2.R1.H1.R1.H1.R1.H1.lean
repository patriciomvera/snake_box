import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33613 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026937272333533268) (lf 972878686393663536) (lf 90117)) (node (lf 26940786663433) (lf 963875879145439284) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734814781461) (lf 1026940570264436826) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 138002265882694) (lf 3293449) (lf 3293449))) (node (node (lf 1155211) (lf 116558702215196) (lf 1155211) (lf 1155211)) (node (lf 131954281685164) (lf 900819989488533558) (lf 131954281685164) (lf 131954281685164)) (node (lf 1558295504352788506) (lf 137998105100300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162439) (lf 855758700689211400) (lf 3162439) (lf 3162439))) (node (node (lf 14161240211) (lf 981884780365135912) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 136353804124246) (lf 13624713411) (lf 13624713411)) (node (lf 1612353544697692198) (lf 134702523695130) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3449251) (lf 738671705165398036) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 8486457146985404858440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 1103492970520854566) (lf 1859795) (lf 1859795)) (node (lf 125351036878859) (lf 972868784883023904) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 1204359) (lf 131950455947370) (lf 130855038550084) (lf 1204359)) (node (lf 3288703019) (lf 109959619084340) (lf 3288703019) (lf 3288703019)) (node (lf 9003002017000365523092) (lf 137997836271624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 5460866824533992112136) (lf 3277077) (lf 3277077))) (node (node (lf 112711552835717) (lf 9150449837458353291292) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 981884782781349942) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 995415378645057692) (lf 1103475377126588436) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3375445) (lf 6272559594774731063308) (lf 3375445) (lf 3375445))) (node (node (lf 1252047979033059346) (lf 981890277923356712) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 117111478853827) (lf 16643981418) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712081609) (lf 138000118136864) (lf 16712081609) (lf 16712081609)) (node (lf 131950455947275) (lf 855765297758978068) (lf 131950455947275) (lf 131950455947275))) (node (node (lf 2617548835) (lf 9150485875051465343020) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 9150666034429723279432) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 1103500667370799146) (lf 7986798647) (lf 7986798647)) (node (lf 12886007872) (lf 122052099489824) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 999910174259494982) (lf 2483134469)) (node (lf 130303739076749) (lf 1026938369496236084) (lf 130303739076749) (lf 130303739076749)) (node (lf 122060287959250) (lf 1103489669972656136) (lf 122060287959250) (lf 122060287959250)) (node (lf 3162407) (lf 693629114103578632) (lf 3162407) (lf 3162407))) (node (node (lf 1695889) (lf 1026906485403975708) (lf 1695889) (lf 1695889)) (node (lf 532525) (lf 12885934144) (lf 532525) (lf 532525)) (node (lf 778329) (lf 138004682407956) (lf 778329) (lf 778329)) (node (lf 3440993) (lf 738667307118886924) (lf 3440993) (lf 3440993))) (node (node (lf 50029859659795) (lf 1026938369496236072) (lf 50029859659795) (lf 50029859659795)) (node (lf 7822338331541218279556) (lf 8043699256020504772672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906480301) (lf 16443621408) (lf 15906480301) (lf 15906480301)) (node (lf 112155286634507) (lf 130853292556310) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 55528894275619) (lf 9150611975841031946284) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989323) (lf 9150666036628746534988) (lf 6375989323) (lf 6375989323)) (node (lf 16711884985) (lf 138004682637360) (lf 16711884985) (lf 16711884985)) (node (lf 15435874315) (lf 999900283352629284) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1122439) (lf 963856087936040988) (lf 1122439) (lf 1122439)) (node (lf 35737416605737) (lf 109963377180726) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900403601495457864) (lf 1103466580496564236) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309873) (lf 6494001586253917896712) (lf 3309873) (lf 3309873))) (node (node (lf 270353) (lf 100059182432296) (lf 270353) (lf 270353)) (node (lf 105565935550622) (lf 13691076684) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 16442245142) (lf 1876069) (lf 1876069)) (node (lf 3506539) (lf 101164465569804) (lf 3506539) (lf 3506539))) (node (node (lf 15944730714125) (lf 963864884029063212) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528713) (lf 8855401031261475225664) (lf 4899528713) (lf 4899528713)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091)) (node (lf 1116987274648551468) (lf 972862187813208090) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1368103) (lf 100064014286900) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 8412697199984778100822) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 1130511271360757822) (lf 3219847) (lf 3219847)) (node (lf 1026926277217255488) (lf 909828290939273254) (lf 1026926277217255488) (lf 1026926277217255488))))) (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 999895880608301104) (lf 155659)) (node (lf 1333091880732508168) (lf 105560230330420) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1531270608053633044) (lf 1080983765792981082) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 16443621446) (lf 3244301) (lf 3244301))) (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8486421108292781178934) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 1103503963892465676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 7969876220142187741192) (lf 3293511) (lf 3293511))) (node (node (lf 10182836931262867980292) (lf 13690830888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15235375299) (lf 14630600794) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 1130511268944838682) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 972858889278324756) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 954873080621727816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 1103503965637296166) (lf 2040053) (lf 2040053)) (node (lf 131948911951883) (lf 96761721258016) (lf 131948911951883) (lf 131948911951883)))) (node (node (node (lf 1335435) (lf 774704900767809564) (lf 15973417030) (lf 1335435)) (node (lf 3288703013) (lf 1026932871938015284) (lf 3288703013) (lf 3288703013)) (node (lf 52232775720983) (lf 1103472077786349576) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 666607513789169672) (lf 3277079) (lf 3277079))) (node (node (lf 7527046280383705464964) (lf 8855337961075482624028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841255) (lf 1080963974583681078) (lf 105015642841255) (lf 105015642841255)) (node (lf 8523604055) (lf 134702523645972) (lf 8523604055) (lf 8523604055)) (node (lf 3490133) (lf 7231790286609372577804) (lf 3490133) (lf 3490133))) (node (node (lf 14563844233) (lf 981894675969933352) (lf 14563844233) (lf 14563844233)) (node (lf 125908377182403) (lf 16644030584) (lf 125908377182403) (lf 125908377182403)) (node (lf 136355549855944) (lf 134702925594656) (lf 136355549855944) (lf 136355549855944)) (node (lf 900805696441352220) (lf 999880487445512212) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 11208532131) (lf 918828890439909420) (lf 11208532131) (lf 11208532131)) (node (lf 130305886822541) (lf 9150539935839179931724) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 138004682588202) (lf 16712130743) (lf 16712130743)) (node (lf 13422911560) (lf 999917870841004064) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 4630814725) (lf 7822194192156302082076) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 117656200593460) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135254830145746) (lf 1103492968507588616) (lf 135254830145746) (lf 135254830145746)) (node (lf 3309863) (lf 101164196823048) (lf 3309863) (lf 3309863))) (node (node (lf 1695879) (lf 819749693805658152) (lf 1695879) (lf 1695879)) (node (lf 368669) (lf 119860189937736) (lf 368669) (lf 368669)) (node (lf 193520355442720) (lf 134701180551190) (lf 193520355442720) (lf 193520355442720)) (node (lf 3391845) (lf 999876089398689804) (lf 3391845) (lf 3391845))) (node (node (lf 10404368998033136959498) (lf 1026940568519524392) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412670172896167501956) (lf 9150503900445091135552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16108085454) (lf 1103475378200330276) (lf 16108085454) (lf 16108085454)) (node (lf 125353386082344) (lf 122058139484182) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 55528894341157) (lf 1035922480751755308) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 8855401042256591503444) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 138001864130628) (lf 2056413) (lf 2056413)) (node (lf 16107044875) (lf 909817289648947236) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 1188972292932182020) (lf 85769020932124) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 62126769446953) (lf 119858981978166) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762043081) (lf 1103472078054785036) (lf 136903762043081) (lf 136903762043081)) (node (lf 3506485) (lf 7969741112153366380552) (lf 3506485) (lf 3506485))) (node (node (lf 11879456905) (lf 112155286732840) (lf 11879456905) (lf 11879456905)) (node (lf 35738356162593) (lf 117661971955796) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 138003205521430) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408241) (lf 882782497476739084) (lf 3408241) (lf 3408241))) (node (node (lf 1946329101) (lf 94565113954348) (lf 1946329101) (lf 1946329101)) (node (lf 5973286921) (lf 8855419045659984740416) (lf 5973286921) (lf 5973286921)) (node (lf 2023669) (lf 134706147655716) (lf 2023669) (lf 2023669)) (node (lf 425995) (lf 101165405093914) (lf 425995) (lf 425995))) (node (node (lf 10846928735012546469922) (lf 14227767348) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14430150867) (lf 8486529212276024311894) (lf 14430150867) (lf 14430150867)) (node (lf 3285391) (lf 1103500668712976446) (lf 3285391) (lf 3285391)) (node (lf 963880280480464968) (lf 882796791127900198) (lf 963880280480464968) (lf 963880280480464968))))) (node (node (node (node (lf 548883) (lf 1080981567373705302) (lf 882809992917844030) (lf 548883)) (node (lf 90068884478223274941366282) (lf 918844280247222324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330785989) (lf 1117019159881777254) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211535) (lf 134706147967050) (lf 3211535) (lf 3211535))) (node (node (lf 81000834017446539126980612) (lf 10470015004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 954863185017077814) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 137998641578004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244363) (lf 999873890375745544) (lf 3244363) (lf 3244363))) (node (node (lf 117108525670547) (lf 15435874344) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505150531) (lf 15301689444) (lf 55530505150531) (lf 55530505150531)) (node (lf 16711999717) (lf 1130522264061280282) (lf 16711999717) (lf 16711999717)) (node (lf 3383707) (lf 747678906701889556) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 7896071249239915102252) (lf 6375858207) (lf 6375858207)) (node (lf 981897982089117834) (lf 8486484168583169130568) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523817079) (lf 1103478677137915946) (lf 8523817079) (lf 8523817079)) (node (lf 8456142859) (lf 118759604551712) (lf 8456142859) (lf 8456142859)))) (node (node (node (lf 1597603) (lf 918820090991149084) (lf 882809985267433534) (lf 1597603)) (node (lf 97318390292645) (lf 112158642372660) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 1103475376321282056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 74768938352648) (lf 3195163) (lf 3195163))) (node (node (lf 253963) (lf 918820093004709916) (lf 253963) (lf 253963)) (node (lf 1107989974287311014) (lf 116561118134336) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245099727) (lf 134700107087892) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490135) (lf 8191020978444014092300) (lf 3490135) (lf 3490135))) (node (node (lf 14496727176) (lf 1117004865827602472) (lf 14496727176) (lf 14496727176)) (node (lf 125908377215173) (lf 8043681241621995257920) (lf 125908377215173) (lf 125908377215173)) (node (lf 199018786078762) (lf 16442245152) (lf 199018786078762) (lf 199018786078762)) (node (lf 1116978478823964700) (lf 4697882646) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 11476983971) (lf 954857687458938924) (lf 11476983971) (lf 11476983971)) (node (lf 1062970472097464460) (lf 9150548943038434689100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1117028512710705334) (lf 138000521019440) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 14362402902) (lf 7969741127546529169444) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 13221568645) (lf 8855211860285916020764) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 119855223881780) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 1103503963624030216) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 972852292208558088) (lf 3195179) (lf 3195179))) (node (node (lf 1140957193) (lf 918828887084204072) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956079) (lf 131954818023496) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181492323) (lf 134701583253526) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 7969732107153134878732) (lf 3359079) (lf 3359079))) (node (node (lf 8043492070650799079562) (lf 136347495776296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12027736546106405347394) (lf 954868681233039424) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 24696987696) (lf 134702523777060) (lf 24696987696) (lf 24696987696)) (node (lf 11543085067) (lf 130855037599766) (lf 11543085067) (lf 11543085067))) (node (node (lf 125905692565667) (lf 1080958477025542188) (lf 125905692565667) (lf 125905692565667)) (node (lf 925775) (lf 8855464092651374805076) (lf 925775) (lf 925775)) (node (lf 137455329968348) (lf 138002266783818) (lf 137455329968348) (lf 137455329968348)) (node (lf 16644137080) (lf 1071975469576552484) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1188989886728896521) (lf 100066027552796) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 91882494649641645491191824) (lf 131953610063926) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564368585) (lf 1130496974353940492) (lf 14564368585) (lf 14564368585)) (node (lf 3244351) (lf 792708305905909768) (lf 3244351) (lf 3244351))) (node (node (lf 1812111379) (lf 125351036878888) (lf 1812111379) (lf 1812111379)) (node (lf 12953567416) (lf 131955623329876) (lf 12953567416) (lf 12953567416)) (node (lf 15906676933) (lf 16846274582) (lf 15906676933) (lf 15906676933)) (node (lf 3359091) (lf 130851279519756) (lf 3359091) (lf 3359091))) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270217) (lf 9150620994035402981440) (lf 14564270217) (lf 14564270217)) (node (lf 2007219) (lf 1130500274633703462) (lf 2007219) (lf 2007219)) (node (lf 109955995041803) (lf 747687700647411744) (lf 109955995041803) (lf 109955995041803))) (node (node (lf 10847144912193109418018) (lf 15435874356) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14698602707) (lf 1026938371241181270) (lf 14698602707) (lf 14698602707)) (node (lf 3449251) (lf 138004682752062) (lf 3449251) (lf 3449251)) (node (lf 1080973870792310856) (lf 828759099868315690) (lf 1080973870792310856) (lf 1080973870792310856))))) (node (node (node (node (lf 1138821) (lf 1035953267681312868) (lf 107764488126532) (lf 1138821)) (node (lf 94569476931722) (lf 1026930672914726964) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 134706148081752) (lf 3326223) (lf 3326223))) (node (node (lf 112710479126669) (lf 8043645193033766928412) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387137825643986964) (lf 9150548930943806783542) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853149) (lf 1103472078591655956) (lf 14832853149) (lf 14832853149)) (node (lf 3178833) (lf 5682263784414951669772) (lf 3178833) (lf 3178833))) (node (node (lf 117108525670533) (lf 1032232) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042054213) (lf 131956831289446) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999689) (lf 137999715434528) (lf 16711999689) (lf 16711999689)) (node (lf 3506559) (lf 1071953478269927444) (lf 3506559) (lf 3506559))) (node (node (lf 122058542669978) (lf 9150449846254446313516) (lf 122058542669978) (lf 122058542669978)) (node (lf 5167947789) (lf 981894678385999944) (lf 5167947789) (lf 5167947789)) (node (lf 8523800679) (lf 1130511270018580522) (lf 8523800679) (lf 8523800679)) (node (lf 900819990092513334) (lf 107756837699616) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 1409359877) (lf 1116978477548240924) (lf 972885277557702724) (lf 1409359877)) (node (lf 130303739125925) (lf 1080980466318344244) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511405016791359471638) (lf 134702523547656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244321) (lf 999873890375352328) (lf 3244321) (lf 3244321))) (node (node (lf 9961593105864873607178) (lf 9150539909450900865052) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16711622839) (lf 126456722931776) (lf 16711622839) (lf 16711622839)) (node (lf 122610177982622) (lf 1103500665894404116) (lf 122610177982622) (lf 122610177982622)) (node (lf 3440987) (lf 6051225687487578062860) (lf 3440987) (lf 3440987))) (node (node (lf 118759605043336) (lf 1035944469373550632) (lf 118759605043336) (lf 118759605043336)) (node (lf 117111747289221) (lf 8855337980866691924032) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 134704670638112) (lf 16175177933) (lf 16175177933)) (node (lf 100059182333963) (lf 792724797103849494) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 15235113123) (lf 963864886713696300) (lf 15235113123) (lf 15235113123)) (node (lf 647243) (lf 981896877409255500) (lf 647243) (lf 647243)) (node (lf 206716307161176) (lf 1130522265537675312) (lf 206716307161176) (lf 206716307161176)) (node (lf 14630871130) (lf 7969786163542802956324) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 11074183301) (lf 864776894657495068) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 125352782102580) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 1103463281961631756) (lf 5973385289) (lf 5973385289)) (node (lf 3178801) (lf 7231862342004387381256) (lf 3178801) (lf 3178801))) (node (node (lf 2214731785) (lf 1026915279751708712) (lf 2214731785) (lf 2214731785)) (node (lf 106115691372703) (lf 117661435084876) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 16845832214) (lf 15369789635) (lf 15369789635)) (node (lf 3359083) (lf 1071950179198124044) (lf 3359083) (lf 3359083))) (node (node (lf 1286173) (lf 864785690750517292) (lf 1286173) (lf 1286173)) (node (lf 4899528773) (lf 8043744292016778559552) (lf 4899528773) (lf 4899528773)) (node (lf 16175177905) (lf 1103489671851704356) (lf 16175177905) (lf 16175177905)) (node (lf 954857688062918700) (lf 738675003700281370) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 1026915284114751620) (lf 918834384642424884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 925769) (lf 1035944470984310868) (lf 925769) (lf 925769)) (node (lf 210015244501054) (lf 138003608961118) (lf 210015244501054) (lf 210015244501054)) (node (lf 900825487650652224) (lf 7969786164642314584102) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 106507) (lf 819740902544556060) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 7527172402059630149686) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 138001058463756) (lf 1794139) (lf 1794139)) (node (lf 3178821) (lf 101164197134344) (lf 3178821) (lf 3178821))) (node (node (lf 10403094675) (lf 8456142888) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 125358687682646) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 6493947549655459119124) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 109962706092076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979623499) (lf 8486421118188385828936) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 1103489671985922086) (lf 2023603) (lf 2023603)) (node (lf 117656804573236) (lf 999889283538255904) (lf 117656804573236) (lf 117656804573236))) (node (node (lf 1035927981061849222) (lf 1032244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 9150666042126304673878) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 1130525565414785092) (lf 3178761) (lf 3178761)) (node (lf 112157300195339) (lf 1071975469979205674) (lf 112157300195339) (lf 112157300195339)))))) (node (node (node (node (node (lf 155653) (lf 1035944471588290644) (lf 999900284157935664) (lf 155653)) (node (lf 26940786647049) (lf 981890277923356724) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 1035947768177016922) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 134704670638150) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 131953275011216) (lf 7896125297933001785398) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610379350171) (lf 1103492968776024076) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211591) (lf 7969849198544423469064) (lf 3211591) (lf 3211591))) (node (node (lf 945853788618653843) (lf 1026920777309929512) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 14161584323) (lf 14362329174) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 138001058578458) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473785) (lf 101165002129428) (lf 3473785) (lf 3473785))) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385788735498) (lf 954873079279550536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1130514568285077542) (lf 1859763) (lf 1859763)) (node (lf 126452897726516) (lf 93463186325536) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1335431) (lf 1117024658043895920) (lf 111063023042630) (lf 1335431)) (node (lf 26941055131661) (lf 954875276826345524) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 1130488177992351752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 5682227753418909384712) (lf 3162391) (lf 3162391))) (node (node (lf 112711552966797) (lf 864776898818342940) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1130496974890811412) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 6493920523659648335884) (lf 3391829) (lf 3391829))) (node (node (lf 1252047979033116695) (lf 1026926274868150312) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 125907571876035) (lf 1032298) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355549855972) (lf 138000520839200) (lf 136355549855972) (lf 136355549855972)) (node (lf 85770966990876) (lf 882786895523250196) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 2885984291) (lf 900814491930394668) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 1117002667207360584) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986667575) (lf 1130522265135022122) (lf 7986667575) (lf 7986667575)) (node (lf 12885426187) (lf 15972483104) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 4630618117) (lf 7084324429206577840156) (lf 999917870841004102) (lf 4630618117)) (node (lf 792728653582860428) (lf 1035945568885194804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621101266) (lf 1130511267736879112) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211559) (lf 738665108095631368) (lf 3211559) (lf 3211559))) (node (node (lf 1302667) (lf 1080949679992946716) (lf 1302667) (lf 1302667)) (node (lf 532509) (lf 112163608428616) (lf 532509) (lf 532509)) (node (lf 6376071201) (lf 137999044263958) (lf 6376071201) (lf 6376071201)) (node (lf 3490145) (lf 101164465258508) (lf 3490145) (lf 3490145))) (node (node (lf 10404098780955983101962) (lf 117654858416168) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412634141899923931268) (lf 8412634137495366893632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192058063) (lf 16846274592) (lf 132507192058063) (lf 132507192058063)) (node (lf 116557292929064) (lf 130853695258646) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 29140078370853) (lf 1026915281496997932) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 1117004866230616140) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 134702926594110) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1106026) (lf 130854233079844) (lf 1106026) (lf 1106026)))) (node (node (node (lf 1368199) (lf 981870486713958428) (lf 1368199) (lf 1368199)) (node (lf 62125695672361) (lf 112162400469046) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441764553) (lf 1130488178260787212) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326257) (lf 828753600028393480) (lf 3326257) (lf 3326257))) (node (node (lf 401425) (lf 426024) (lf 401425) (lf 401425)) (node (lf 12819284126) (lf 131955086458956) (lf 12819284126) (lf 12819284126)) (node (lf 195719848542276) (lf 16844898326) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539307) (lf 909828289194442764) (lf 3539307) (lf 3539307))) (node (node (lf 18143888187405) (lf 981879282806980652) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286981) (lf 9150548936441364922432) (lf 5973286981) (lf 5973286981)) (node (lf 811059) (lf 1103500666968145956) (lf 811059) (lf 811059)) (node (lf 94567060717612) (lf 7969732114849716273178) (lf 94567060717612) (lf 94567060717612))) (node (node (lf 30239321546787) (lf 12885426228) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107603027) (lf 8855419057754612645974) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 134702925660222) (lf 3227907) (lf 3227907)) (node (lf 1035933476472012864) (lf 972878685722574886) (lf 1035933476472012864) (lf 1035933476472012864))))) (node (node (node (node (lf 286731) (lf 981902375571374166) (lf 130853695438896) (lf 286731)) (node (lf 1400875) (lf 1080969471201902644) (lf 1400875) (lf 1400875)) (node (lf 1531272257522401300) (lf 1117012562812010586) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 16846274630) (lf 3260685) (lf 3260685))) (node (node (lf 42334217805837) (lf 10469851164) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187619) (lf 8855355989767643299894) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 1130525561656688652) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 8191237149027105013768) (lf 3342663) (lf 3342663))) (node (node (lf 10182981046450943836164) (lf 14227767336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1017928978064244931) (lf 131956025983066) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040911015) (lf 137999044624410) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 828752501322055700) (lf 3219847) (lf 3219847))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 927853687049044106) (lf 8043744296414825070664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 1130525563401519142) (lf 2007269) (lf 2007269)) (node (lf 136347495333899) (lf 130853695258656) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 1597579) (lf 85765396955164) (lf 999917876880851032) (lf 1597579)) (node (lf 26941055082509) (lf 1035940071326974004) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1130493675550572552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 7231790284410349322248) (lf 3293463) (lf 3293463))) (node (node (lf 7527046286980976582794) (lf 8043699236229295472668) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855785096552530086) (lf 1116992771602710582) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8523604047) (lf 1103486372243030036) (lf 8523604047) (lf 8523604047)) (node (lf 3359063) (lf 666609715362562060) (lf 3359063) (lf 3359063))) (node (node (lf 14564139157) (lf 963882476215304232) (lf 14564139157) (lf 14564139157)) (node (lf 117111747322053) (lf 7527172407557188288576) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549839560) (lf 138001460477984) (lf 136355549839560) (lf 136355549839560)) (node (lf 918820095219302428) (lf 130851816390676) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 11476967587) (lf 8412670155297269645356) (lf 11476967587) (lf 11476967587)) (node (lf 1062970472097464516) (lf 954875279644983372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577781975) (lf 1130507971886301232) (lf 16577781975) (lf 16577781975)) (node (lf 13691347020) (lf 130856379940896) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 9463472261) (lf 8412490002516081475612) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1026940568519524404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777753) (lf 1130514566271811592) (lf 1777753) (lf 1777753)) (node (lf 3326247) (lf 882780298318970888) (lf 3326247) (lf 3326247))) (node (node (lf 1695903) (lf 11543085096) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 137999715434518) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 130851279208460) (lf 3424613) (lf 3424613))) (node (node (lf 120407194837147) (lf 119855223881768) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687899719) (lf 7896161332227578953792) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235982) (lf 1130496975964553252) (lf 131957436235982) (lf 131957436235982)) (node (lf 126452897726504) (lf 15973416982) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 88253503491431971867082756) (lf 1116987273641803820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130856783569098) (lf 9150548947436481200212) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007277) (lf 16443179078) (lf 2007277) (lf 2007277)) (node (lf 16107266160) (lf 972867685371658276) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1188989885118226436) (lf 1080949679992504348) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 62125695639569) (lf 125356540198966) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564384969) (lf 1130493675819008012) (lf 14564384969) (lf 14564384969)) (node (lf 3522869) (lf 6494019600652427411464) (lf 3522869) (lf 3522869))) (node (node (lf 96766755176584) (lf 116553870114856) (lf 96766755176584) (lf 96766755176584)) (node (lf 106115691389105) (lf 119860995244116) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848296484) (lf 134705073340438) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441009) (lf 7969876222341210996748) (lf 3441009) (lf 3441009))) (node (node (lf 86322065875085) (lf 1080958476085526572) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270277) (lf 9150566950839874437184) (lf 14564270277) (lf 14564270277)) (node (lf 2056437) (lf 138004682539044) (lf 2056437) (lf 2056437)) (node (lf 1138740) (lf 130854232997914) (lf 1138740) (lf 1138740))) (node (node (lf 10847144907794660253730) (lf 14362001460) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14698586323) (lf 1026938369899003990) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 1130522266477199422) (lf 3318163) (lf 3318163)) (node (lf 1026930675263766600) (lf 972868784883286054) (lf 1026930675263766600) (lf 1026930675263766600))))) (node (node (node (node (lf 548899) (lf 1117010364392734806) (lf 104465953243198) (lf 548899)) (node (lf 10994736874783114616842) (lf 954873077803057204) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 117112149942421) (lf 136347898544234) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 138004682850378) (lf 3244303) (lf 3244303))) (node (node (lf 81000834017453136398098436) (lf 7379562406379015110684) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282388627) (lf 8043744286519220420662) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 1130488178797658132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342667) (lf 8191327221019652587528) (lf 3342667) (lf 3342667))) (node (node (lf 10537312389) (lf 868392) (lf 10537312389) (lf 10537312389)) (node (lf 55531042021443) (lf 131956697071716) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023753) (lf 1130525562596212762) (lf 15504023753) (lf 15504023753)) (node (lf 3408255) (lf 765693305211404308) (lf 3408255) (lf 3408255))) (node (node (lf 12819095707) (lf 8043645201829859950636) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 981894677043822664) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 1130500274902138922) (lf 8121147495) (lf 8121147495)) (node (lf 12214951990) (lf 882809985133166624) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 7158066364012550996100) (lf 963856087935942684) (lf 7969876249829001691198) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 963886874261880884) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426780905495) (lf 1130496974085505032) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 747672307484508168) (lf 3244315) (lf 3244315))) (node (node (lf 385055) (lf 8855355975473992138780) (lf 385055) (lf 385055)) (node (lf 1107989974220161190) (lf 117660629778496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245099679) (lf 137998641971220) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277145) (lf 1071938084570038284) (lf 3277145) (lf 3277145))) (node (node (lf 14497022100) (lf 112158642372648) (lf 14497022100) (lf 14497022100)) (node (lf 117111478853765) (lf 8412616123096857378880) (lf 117111478853765) (lf 117111478853765)) (node (lf 199018785882154) (lf 16844898336) (lf 199018785882154) (lf 199018785882154)) (node (lf 94560953106443) (lf 747687700647411734) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 12013854883) (lf 8043744281021662281772) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 8486484170782192386124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 1103492971191943216) (lf 2039929) (lf 2039929)) (node (lf 14362001419) (lf 828755800930730020) (lf 14362001419) (lf 14362001419)))) (node (node (node (lf 10000375941) (lf 9150359765465805717532) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1035953265466703924) (lf 3154468903) (lf 3154468903)) (node (lf 5973401673) (lf 1130525561388253192) (lf 5973401673) (lf 5973401673)) (node (lf 3260715) (lf 999873890375434248) (lf 3260715) (lf 3260715))) (node (node (lf 2214731789) (lf 954857684640038952) (lf 2214731789) (lf 2214731789)) (node (lf 69823216672815) (lf 136352864600136) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913024035) (lf 138000118136854) (lf 6913024035) (lf 6913024035)) (node (lf 3408231) (lf 828753600296828940) (lf 3408231) (lf 3408231))) (node (node (lf 981871590655615114) (lf 8456585256) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12027736550504854519879) (lf 8855392024062220468288) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16175194349) (lf 138001058660388) (lf 16175194349) (lf 16175194349)) (node (lf 11543863340) (lf 118753161953302) (lf 11543863340) (lf 11543863340))) (node (node (lf 125905692565637) (lf 1116987274044571692) (lf 125905692565637) (lf 125905692565637)) (node (lf 630857) (lf 9150611997831264501844) (lf 630857) (lf 630857)) (node (lf 210015244697694) (lf 134704671424600) (lf 210015244697694) (lf 210015244697694)) (node (lf 1106046) (lf 828755801064947750) (lf 1106046) (lf 1106046)))) (node (node (node (lf 13490004101) (lf 7379517370382741323804) (lf 13490004101) (lf 13490004101)) (node (lf 91882494649641645491159056) (lf 136351656640566) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885013) (lf 1103478675124649996) (lf 16711885013) (lf 16711885013)) (node (lf 3277119) (lf 7969786148149640167432) (lf 3277119) (lf 3277119))) (node (node (lf 1812127763) (lf 126450682724392) (lf 1812127763) (lf 1812127763)) (node (lf 12953567408) (lf 136353669906516) (lf 12953567408) (lf 12953567408)) (node (lf 15369543845) (lf 134700509429786) (lf 15369543845) (lf 15369543845)) (node (lf 3391859) (lf 8191327223218675843084) (lf 3391859) (lf 3391859))) (node (node (lf 86321998758028) (lf 8412535047308448284716) (lf 86321998758028) (lf 86321998758028)) (node (lf 118760746287240) (lf 1116998268758081600) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056439) (lf 134702523793446) (lf 2056439) (lf 2056439)) (node (lf 112155286732811) (lf 792723697592205344) (lf 112155286732811) (lf 112155286732811))) (node (node (lf 127005875298467) (lf 868404) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 9150621006130030886998) (lf 14430134467) (lf 14430134467)) (node (lf 3482023) (lf 134703328313412) (lf 3482023) (lf 3482023)) (node (lf 1117002667811340360) (lf 130854233129002) (lf 1117002667811340360) (lf 1117002667811340360))))) (node (node (node (node (lf 1204357) (lf 1080989263955099748) (lf 909834889216999492) (lf 1204357)) (node (lf 11476942986) (lf 1035937872303685684) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834406084) (lf 1103463281693196296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178773) (lf 138004682965080) (lf 3178773) (lf 3178773))) (node (node (lf 112711552868493) (lf 8412580074508629049372) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 963870384271835190) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045)) (node (lf 3211601) (lf 666609712812425228) (lf 3211601) (lf 3211601))) (node (node (lf 954848892909928580) (lf 900825483422728232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 136354877866086) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081637) (lf 134701314785312) (lf 16712081637) (lf 16712081637)) (node (lf 9060024331) (lf 882806691967041556) (lf 9060024331) (lf 9060024331))) (node (node (lf 4362346525) (lf 864785694911365164) (lf 4362346525) (lf 4362346525)) (node (lf 1495237412451287052) (lf 1035937873914544200) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800663) (lf 134701583482922) (lf 8523800663) (lf 8523800663)) (node (lf 963870384875814966) (lf 972885277557686304) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 2483101701) (lf 85770363011100) (lf 999906875724578884) (lf 2483101701)) (node (lf 97318390243469) (lf 1117009263874179124) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110882003) (lf 138001058430984) (lf 122610110882003) (lf 122610110882003)) (node (lf 3277089) (lf 693629111553441800) (lf 3277089) (lf 3277089))) (node (node (lf 1187979) (lf 8412679153700431380508) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 12885770304) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 1130522263658627092) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473755) (lf 828747003226963980) (lf 3473755) (lf 3473755))) (node (node (lf 1269787) (lf 1117009263874179112) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 9150485886046581620800) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 138003205521440) (lf 16175177901) (lf 16175177901)) (node (lf 105562176487464) (lf 101166210138134) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 647239) (lf 8486529206778466173004) (lf 647239) (lf 647239)) (node (lf 25233924184) (lf 1103503966308384816) (lf 25233924184) (lf 25233924184)) (node (lf 15301927012) (lf 882806693040783396) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 13221666949) (lf 900805692213329948) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 1080990361923141684) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901717) (lf 1130484879725854732) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 738665110377365512) (lf 3211569) (lf 3211569))) (node (node (lf 3288473609) (lf 1080958476085461032) (lf 3288473609) (lf 3288473609)) (node (lf 105565935550622) (lf 119860458373196) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789603) (lf 134702925594646) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 828759097855049740) (lf 3391851) (lf 3391851))) (node (node (lf 18143888236565) (lf 900814488306352172) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964805) (lf 8412679173491640680512) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507124990128) (lf 134701180829732) (lf 132507124990128) (lf 132507124990128)) (node (lf 1026915279751708683) (lf 101165404782618) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 125355399856260) (lf 981884780365135924) (lf 125355399856260) (lf 125355399856260)) (node (lf 598033) (lf 1080980466318524500) (lf 598033) (lf 598033)) (node (lf 3162371) (lf 16443621560) (lf 3162371) (lf 3162371)) (node (lf 954868683179196480) (lf 855785095410728998) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 132503030833297) (lf 8043681236124437119030) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 909828288926007304) (lf 3195205) (lf 3195205))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 126458199326806) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 1130494776270176282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375481) (lf 828747003763834900) (lf 3375481) (lf 3375481))) (node (node (lf 120956816359564) (lf 112161729380396) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829979639883) (lf 918844282260521032) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 1130511269750145062) (lf 2056419) (lf 2056419)) (node (lf 117653515960331) (lf 792724797103849504) (lf 117653515960331) (lf 117653515960331))) (node (node (lf 126456052375686) (lf 900825483422728244) (lf 126456052375686) (lf 126456052375686)) (node (lf 8043744303020015894674) (lf 1080981566769725526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 134706147917892) (lf 3211529) (lf 3211529)) (node (lf 1080976069815566412) (lf 855785096081817648) (lf 1080976069815566412) (lf 1080976069815566412)))))) (node (node (node (node (node (lf 286725) (lf 1080980467862077524) (lf 882802288686039088) (lf 286725)) (node (lf 1333091880732508196) (lf 1026926274868150324) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531272257522516036) (lf 8855473103149164445786) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 134705073340486) (lf 3178765) (lf 3178765))) (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (node (lf 131954281685136) (lf 8043699250522946633782) (lf 131954281685136) (lf 131954281685136)) (node (lf 122610245066955) (lf 1130514566540247052) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227975) (lf 882780298453483528) (lf 3227975) (lf 3227975))) (node (node (lf 1220629) (lf 12885426216) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 125358956118106) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 1130507970409906202) (lf 16040911075) (lf 16040911075)) (node (lf 3506553) (lf 882786895388737556) (lf 3506553) (lf 3506553))) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 120410416455883) (lf 8855392028460266979400) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 1103500667102363686) (lf 1728691) (lf 1728691)) (node (lf 7113965579) (lf 130853292556320) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 1597575) (lf 131950456062064) (lf 118759604551750) (lf 1597575)) (node (lf 3020251173) (lf 963882476215304244) (lf 3020251173) (lf 3020251173)) (node (lf 1761367) (lf 134699301470216) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 630578716770140168) (lf 3211543) (lf 3211543))) (node (node (lf 6346382602072256233604) (lf 7527172387765978988572) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091763) (lf 9150620988537844842550) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087639) (lf 1103478675661520916) (lf 6376087639) (lf 6376087639)) (node (lf 3424597) (lf 828743704692031500) (lf 3424597) (lf 3424597))) (node (node (lf 10256777044239291965458) (lf 105560230330408) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 117111747289283) (lf 136355548954736) (lf 117111747289283) (lf 117111747289283)) (node (lf 131956832239816) (lf 16443179040) (lf 131956832239816) (lf 131956832239816)) (node (lf 10469212171) (lf 7969876226739257507860) (lf 10469212171) (lf 10469212171))) (node (node (lf 6644080675) (lf 8412634126500250615852) (lf 6644080675) (lf 6644080675)) (node (lf 130305886871693) (lf 8486457149184428113996) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 1130525563669954602) (lf 16712130791) (lf 16712130791)) (node (lf 13422878792) (lf 972888576092618784) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 2483200005) (lf 7379472334386467536924) (lf 8191327257303536304202) (lf 2483200005)) (node (lf 1062946280693907620) (lf 1080981565829988404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135254427492562) (lf 134699301781512) (lf 135254427492562) (lf 135254427492562)) (node (lf 3227943) (lf 747672307484590088) (lf 3227943) (lf 3227943))) (node (node (lf 1695883) (lf 9150666010240467468316) (lf 1695883) (lf 1695883)) (node (lf 434221) (lf 116561655005256) (lf 434221) (lf 434221)) (node (lf 778273) (lf 16441933846) (lf 778273) (lf 778273)) (node (lf 3514795) (lf 76970511826956) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1117010363385823272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670170696942895236) (lf 8486421113790339317824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16108085478) (lf 1103473179177041956) (lf 16108085478) (lf 16108085478)) (node (lf 116553870016523) (lf 107764488110102) (lf 116553870016523) (lf 116553870016523))) (node (node (lf 55528357437477) (lf 1035922479409578028) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 8043744303011894837332) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 138001461477438) (lf 2056411) (lf 2056411)) (node (lf 868363) (lf 855774093852000292) (lf 868363) (lf 868363)))) (node (node (node (lf 1122313) (lf 1026906483658752028) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 116560447045686) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043093) (lf 134699569905676) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391797) (lf 7231871349203642138632) (lf 3391797) (lf 3391797))) (node (node (lf 9731940489) (lf 105557411659816) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 136353133035596) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 138002265882646) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 972878683977744396) (lf 3285391) (lf 3285391))) (node (node (lf 2214830101) (lf 1026915279751774252) (lf 2214830101) (lf 2214830101)) (node (lf 4899512329) (lf 8412697187890150195264) (lf 4899512329) (lf 4899512329)) (node (lf 679987) (lf 1103503965503078436) (lf 679987) (lf 679987)) (node (lf 100064618266676) (lf 828753601236353050) (lf 100064618266676) (lf 100064618266676))) (node (node (lf 30239724216359) (lf 13422362676) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 138001460543550) (lf 3252619) (lf 3252619)) (node (lf 918844284206678088) (lf 999900283486847014) (lf 918844284206678088) (lf 918844284206678088))))) (node (node (node (node (lf 548875) (lf 1026938371845161046) (lf 8191327243009885143088) (lf 548875)) (node (lf 58827026571307) (lf 1116998268757737524) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307530437) (lf 9150666049822886068324) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326221) (lf 1130522267282505802) (lf 3326221) (lf 3326221))) (node (node (lf 80999653353768227677749252) (lf 131951865233436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405347) (lf 9150503894947532996662) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956933029675210) (lf 134706147459084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162443) (lf 909801896486158344) (lf 3162443) (lf 3162443))) (node (node (lf 10537312403) (lf 14630469672) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 136354072559706) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1130514567479771162) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 738671707447132180) (lf 3416479) (lf 3416479))) (node (node (lf 4228112407) (lf 11543756844) (lf 4228112407) (lf 4228112407)) (node (lf 981897982156300426) (lf 9150548940839411433544) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 134706147672102) (lf 2007253) (lf 2007253)) (node (lf 136348770959412) (lf 107764488110112) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1335443) (lf 10469310492) (lf 130856380727384) (lf 1335443)) (node (lf 3288702989) (lf 1080976068271767604) (lf 3288702989) (lf 3288702989)) (node (lf 47834326425623) (lf 1103473177297993736) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326231) (lf 666607516339306504) (lf 3326231) (lf 3326231))) (node (node (lf 7527046286980775231620) (lf 8412634117704157593628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974287311026) (lf 109964048269376) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8523603999) (lf 1130507970007253012) (lf 8523603999) (lf 8523603999)) (node (lf 3408215) (lf 7453151215494289850380) (lf 3408215) (lf 3408215))) (node (node (lf 14564139145) (lf 981896874993221672) (lf 14564139145) (lf 14564139145)) (node (lf 125907840344261) (lf 7822320312737077985344) (lf 125907840344261) (lf 125907840344261)) (node (lf 58830516477995) (lf 134703328296992) (lf 58830516477995) (lf 58830516477995)) (node (lf 963856091224653852) (lf 91262015504406) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 12013838499) (lf 8486457131592242069548) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 8043744298613848326220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 1103489672657010736) (lf 16577781943) (lf 16577781943)) (node (lf 14228185172) (lf 828753601907441700) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 10000343173) (lf 8486276978811053899804) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 1080983764853276724) (lf 3288719403) (lf 3288719403)) (node (lf 5973401685) (lf 1103500665089097736) (lf 5973401685) (lf 5973401685)) (node (lf 3408169) (lf 74771488571400) (lf 3408169) (lf 3408169))) (node (node (lf 927828394321723526) (lf 864785690750451752) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35738356211759) (lf 126457259802696) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 134701314785302) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 828752500785184780) (lf 3457381) (lf 3457381))) (node (node (lf 120407060603027) (lf 1117018059967332392) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687948871) (lf 8412670166292385923136) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040902862) (lf 1103478676735262756) (lf 16040902862) (lf 16040902862)) (node (lf 131950455947304) (lf 104458302767126) (lf 131950455947304) (lf 131950455947304))) (node (node (lf 88255274378863047984037892) (lf 94566456573996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 647241) (lf 963886876946251860) (lf 647241) (lf 647241)) (node (lf 2007261) (lf 16845832262) (lf 2007261) (lf 2007261)) (node (lf 16644104312) (lf 999889283538534436) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 9740205152083120300036) (lf 1116978477548339228) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 91880723694654925561987088) (lf 126456051843126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711885015) (lf 1103473177566429196) (lf 16711885015) (lf 16711885015)) (node (lf 3359031) (lf 828759097586614280) (lf 3359031) (lf 3359031))) (node (node (lf 1204243) (lf 117653515960360) (lf 1204243) (lf 1204243)) (node (lf 106115624272048) (lf 126458065109076) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789637) (lf 138003608223766) (lf 15369789637) (lf 15369789637)) (node (lf 3457393) (lf 972854491232124940) (lf 3457393) (lf 3457393))) (node (node (lf 121506572230805) (lf 1116987273641361452) (lf 121506572230805) (lf 121506572230805)) (node (lf 119310502109321) (lf 8855464081656258527296) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 1130496976098770982) (lf 2007267) (lf 2007267)) (node (lf 105562176487476) (lf 999883785980395546) (lf 105562176487476) (lf 105562176487476))) (node (node (lf 10847144912192706764834) (lf 14630469684) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14295916739) (lf 8855464093750886432854) (lf 14295916739) (lf 14295916739)) (node (lf 3326211) (lf 1103503967247908926) (lf 3326211) (lf 3326211)) (node (lf 1035937874518523976) (lf 999890383050162214) (lf 1035937874518523976) (lf 1035937874518523976))))) (node (node (node (node (lf 9518817198302440800260) (lf 117656804900950) (lf 972881985465417790) (lf 9518817198302440800260)) (node (lf 10994736874783047434250) (lf 963880277192015924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510599237829) (lf 1117024657439916144) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 1103503968992739416) (lf 3260687) (lf 3260687))) (node (node (lf 112709673787525) (lf 7527136358968959959068) (lf 112709673787525) (lf 112709673787525)) (node (lf 100067571941522) (lf 8412679167994082541622) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853205) (lf 134700106776596) (lf 14832853205) (lf 14832853205)) (node (lf 3391821) (lf 1071975467697504264) (lf 3391821) (lf 3391821))) (node (node (lf 14295474325) (lf 16107044904) (lf 14295474325) (lf 14295474325)) (node (lf 46734412161093) (lf 136354743648356) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081639) (lf 138004682457114) (lf 16712081639) (lf 16712081639)) (node (lf 3441023) (lf 1071950179734994964) (lf 3441023) (lf 3441023))) (node (node (lf 14966579355) (lf 8412580083304722071596) (lf 14966579355) (lf 14966579355)) (node (lf 5167996997) (lf 8855419050058031251528) (lf 5167996997) (lf 5167996997)) (node (lf 8121147479) (lf 138001058709546) (lf 8121147479) (lf 8121147479)) (node (lf 864791193073483830) (lf 972881979022753824) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 1089541) (lf 1026906483658653724) (lf 972881979022819390) (lf 1089541)) (node (lf 130304007577771) (lf 1026937269984591924) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151174) (lf 1103478674856214536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178785) (lf 882780298318888968) (lf 3178785) (lf 3178785))) (node (node (lf 647199) (lf 9150503880653881835548) (lf 647199) (lf 647199)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (node (lf 122610177982670) (lf 1103492969312894996) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359067) (lf 76967961608204) (lf 3359067) (lf 3359067))) (node (node (lf 118759605043336) (lf 963886874261880872) (lf 118759605043336) (lf 118759605043336)) (node (lf 125907571875973) (lf 8486403099391829803072) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630361895557480490) (lf 134703730999328) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9060122664) (lf 101166075904022) (lf 9060122664) (lf 9060122664))) (node (node (lf 15235080355) (lf 8412679162496524402732) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097415308) (lf 981896876067078220) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 206716307161176) (lf 1130514568956166192) (lf 206716307161176) (lf 206716307161176)) (node (lf 14362435670) (lf 828759099465662500) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 11074117765) (lf 819740897712701468) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1080989262411497524) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 134706147426312) (lf 8120901719) (lf 8120901719)) (node (lf 3309867) (lf 6125057697579801018376) (lf 3309867) (lf 3309867))) (node (node (lf 3288473613) (lf 963864884028997672) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893667069982) (lf 13422805064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181459491) (lf 138000520839190) (lf 7181459491) (lf 7181459491)) (node (lf 3424615) (lf 747674508655378444) (lf 3424615) (lf 3424615))) (node (node (lf 981870491076804746) (lf 819749693805723692) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12027736550504854511682) (lf 9150539929242110165056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507192107185) (lf 1103486373316771876) (lf 132507192107185) (lf 132507192107185)) (node (lf 900814492534374444) (lf 122052099489814) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 94569074278532) (lf 12214255668) (lf 94569074278532) (lf 94569074278532)) (node (lf 7583932489) (lf 1026937271729553492) (lf 7583932489) (lf 7583932489)) (node (lf 210015244697662) (lf 138003206307928) (lf 210015244697662) (lf 210015244697662)) (node (lf 1032203) (lf 828759099599880230) (lf 1032203) (lf 1032203)))) (node (node (node (lf 13490069641) (lf 7527091322972686172188) (lf 13490069641) (lf 13490069641)) (node (lf 91882494649641645356941328) (lf 8043645207327418089526) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 16711885001) (lf 1130500272888872972) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 855785093397463048) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 131948911951912) (lf 3422773267) (lf 3422773267)) (node (lf 12953518256) (lf 14228111444) (lf 12953518256) (lf 12953518256)) (node (lf 130307497435301) (lf 137999044313114) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424627) (lf 6051225691885624573972) (lf 3424627) (lf 3424627))) (node (node (lf 120956816408724) (lf 819749698637578284) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 138001058676774) (lf 2023651) (lf 2023651)) (node (lf 116557292929076) (lf 101166075904032) (lf 116557292929076) (lf 116557292929076))) (node (node (lf 100066766635142) (lf 16107044916) (lf 100066766635142) (lf 100066766635142)) (node (lf 14430134419) (lf 1035945570495938646) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 138001863196740) (lf 3514795) (lf 3514795)) (node (lf 109960223506504) (lf 972870983906541610) (lf 109960223506504) (lf 109960223506504))))) (node (node (node (node (lf 1335429) (lf 126452897759334) (lf 972885284000301124) (lf 1335429)) (node (lf 1417261) (lf 1080973869248479284) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1130484879457419272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 134706148130910) (lf 3195157) (lf 3195157))) (node (node (lf 95118293049477) (lf 8486367050803601473564) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 8412697182392592056374) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 1103473178103300116) (lf 14832803997) (lf 14832803997)) (node (lf 3244369) (lf 6051198665889813790732) (lf 3244369) (lf 3244369))) (node (node (lf 1252030385236402194) (lf 918839882200645672) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 97926090784102505085681668) (lf 15436071014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175112393) (lf 137999849668640) (lf 16175112393) (lf 16175112393)) (node (lf 100064618266635) (lf 101165002440724) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 10625612834976808796176) (lf 7896107278036934131756) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 121509793849541) (lf 1080973869248757832) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800631) (lf 138000118366250) (lf 8523800631) (lf 8523800631)) (node (lf 1026920779659116598) (lf 999906875724562464) (lf 1026920779659116598) (lf 1026920779659116598)))) (node (node (node (lf 4630585349) (lf 774704901304713244) (lf 130855037616196) (lf 4630585349)) (node (lf 130304007577765) (lf 116556688949300) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653084887) (lf 1103486371437723656) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195173) (lf 828747002958528520) (lf 3195173) (lf 3195173))) (node (node (lf 1187975) (lf 8855464061865049227292) (lf 1187975) (lf 1187975)) (node (lf 136352328261814) (lf 131954281152576) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609909481630) (lf 1130525562193559572) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490139) (lf 693631313126834188) (lf 3490139) (lf 3490139))) (node (node (lf 50029859676187) (lf 116556688949288) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182341) (lf 900825487046672448) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 134705073340448) (lf 15906676941) (lf 15906676941)) (node (lf 109960223064104) (lf 91264163037206) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 1351717) (lf 981879283881033772) (lf 1351717) (lf 1351717)) (node (lf 778319) (lf 9150611993433217990732) (lf 778319) (lf 778319)) (node (lf 16712130777) (lf 1130525564072607792) (lf 16712130777) (lf 16712130777)) (node (lf 15301640203) (lf 101166076182564) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 13221798021) (lf 918820090991247388) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688745) (lf 131949851967540) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426865737) (lf 134699569823756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244337) (lf 7969732104954111623176) (lf 3244337) (lf 3244337))) (node (node (lf 139273) (lf 1116987273641295912) (lf 139273) (lf 139273)) (node (lf 12886466742) (lf 125358016593996) (lf 12886466742) (lf 12886466742)) (node (lf 15504007363) (lf 138001460477974) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 1071953477733056524) (lf 3441003) (lf 3441003))) (node (node (lf 18143888236557) (lf 918828887084269612) (lf 18143888236557) (lf 18143888236557)) (node (lf 40136939708425) (lf 8486466149786613104704) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 137999715713060) (lf 974947) (lf 974947)) (node (lf 94565113888779) (lf 882790193923620890) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 1026915284114751620) (lf 1026920777309929524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396716463577138528272) (lf 9150666041026793046100) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3187075) (lf 16846274744) (lf 3187075) (lf 3187075)) (node (lf 963875882433953856) (lf 882806693175001126) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 352267) (lf 109961632350236) (lf 352267) (lf 352267)) (node (lf 132504104607889) (lf 8486403093894271664182) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1103489670241091596) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227973) (lf 972878683709308936) (lf 3227973) (lf 3227973))) (node (node (lf 14161191059) (lf 918834384642424872) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 14362165334) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 1130496975293464602) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408249) (lf 693635711173345300) (lf 3408249) (lf 3408249))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 58829979607107) (lf 9150503904843137646664) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 134701315047462) (lf 2056403) (lf 2056403)) (node (lf 119852807651339) (lf 101166210138144) (lf 119852807651339) (lf 119852807651339))) (node (node (lf 26940786663461) (lf 918839882200645684) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 1117010363788755030) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 138004682801220) (lf 3227913) (lf 3227913)) (node (lf 963886877550231636) (lf 882806693846089776) (lf 963886877550231636) (lf 963886877550231636)))))) (node (node (node (node (node (lf 548869) (lf 1117009264881107028) (lf 7969876242132420296752) (lf 548869)) (node (lf 1333088032240467976) (lf 1035933474257109044) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531272257522515988) (lf 1080983764853407834) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 138003608223814) (lf 3195149) (lf 3195149))) (node (node (lf 1663115) (lf 125354795368476) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 8412634131997808754742) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1103500665357533196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 7453367386077380771848) (lf 3260743) (lf 3260743))) (node (node (lf 46732801187861) (lf 13422362664) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 126458467762266) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 1103489671180615706) (lf 15504007335) (lf 15504007335)) (node (lf 3539321) (lf 81368558338068) (lf 3539321) (lf 3539321))) (node (node (lf 2080595991) (lf 11543593004) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 9150539933640156676168) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 1130522264866586662) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 131950455947316) (lf 101166881308704) (lf 131950455947316) (lf 131950455947316)))) (node (node (node (lf 1204363) (lf 136348502573176) (lf 122058139484230) (lf 1204363)) (node (lf 24741897609229) (lf 981896874993221684) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 137997836353544) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227927) (lf 8190984947447971807240) (lf 3227927) (lf 3227927))) (node (node (lf 7526974222789667537028) (lf 8486403079600620503068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091751) (lf 1035927978309894198) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523604059) (lf 1130500273425743892) (lf 8523604059) (lf 8523604059)) (node (lf 3473749) (lf 7010429357724455305228) (lf 3473749) (lf 3473749))) (node (node (lf 12416360585) (lf 105561572507688) (lf 12416360585) (lf 12416360585)) (node (lf 125907840311491) (lf 16107159664) (lf 125907840311491) (lf 125907840311491)) (node (lf 136354878750920) (lf 16845832224) (lf 136354878750920) (lf 136354878750920)) (node (lf 10470121500) (lf 909808493555925012) (lf 10470121500) (lf 10470121500))) (node (node (lf 2886000675) (lf 8855355984270085161004) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 8855392030659290234956) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130775) (lf 134706147704874) (lf 16712130775) (lf 16712130775)) (node (lf 13422362635) (lf 999910174259494944) (lf 13422362635) (lf 13422362635)))) (node (node (node (lf 4630683653) (lf 7527046286976412385308) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 1117010363385823284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135254830153943) (lf 137997836664840) (lf 135254830153943) (lf 135254830153943)) (node (lf 3260711) (lf 792708304429383688) (lf 3260711) (lf 3260711))) (node (node (lf 1302663) (lf 94561490010152) (lf 1302663) (lf 1302663)) (node (lf 434205) (lf 117661166649416) (lf 434205) (lf 434205)) (node (lf 729121) (lf 16844587030) (lf 729121) (lf 729121)) (node (lf 3375461) (lf 972854491231813644) (lf 3375461) (lf 3375461))) (node (node (lf 10404368998033204142090) (lf 117656200593448) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8412670172895966150788) (lf 8855355995265201438784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235982) (lf 1130494776941264932) (lf 131957436235982) (lf 131957436235982)) (node (lf 117656804573224) (lf 12348604438) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 55528894308389) (lf 9150620983040286703660) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 8412679184486756958292) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 134703329247300) (lf 2056429) (lf 2056429)) (node (lf 1138794) (lf 882795691616272420) (lf 1138794) (lf 1138794)))) (node (node (node (lf 40134925950981) (lf 1035913683047710748) (lf 40134925950981) (lf 40134925950981)) (node (lf 35737416572945) (lf 117659958689846) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564384981) (lf 137998104789004) (lf 14564384981) (lf 14564384981)) (node (lf 3473717) (lf 747672309632122888) (lf 3473717) (lf 3473717))) (node (node (lf 11879456909) (lf 109955995041832) (lf 11879456909) (lf 11879456909)) (node (lf 4362592289) (lf 13691240524) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 134704670638102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 999900281742016524) (lf 3375473) (lf 3375473))) (node (node (lf 2214830093) (lf 1035922479140732972) (lf 2214830093) (lf 2214830093)) (node (lf 48933166948361) (lf 8486484164185122619456) (lf 48933166948361) (lf 48933166948361)) (node (lf 1666396739890462770) (lf 1130525563267301412) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1105972) (lf 882806692369694746) (lf 1105972) (lf 1105972))) (node (node (lf 56628540153895) (lf 13690830900) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839151123) (lf 981902374967394390) (lf 5839151123) (lf 5839151123)) (node (lf 3260675) (lf 1130514569895690302) (lf 3260675) (lf 3260675)) (node (lf 954873081225707592) (lf 130854233096230) (lf 954873081225707592) (lf 954873081225707592))))) (node (node (node (node (lf 286739) (lf 1035945571099918422) (lf 1071975470381858864) (lf 286739)) (node (lf 10994466657705893576714) (lf 105561572507700) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307530389) (lf 1117018060370149476) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 1130525565817438282) (lf 3162383) (lf 3162383))) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405331) (lf 918834387998048310) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675162) (lf 138004682342412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195211) (lf 972852292208869384) (lf 3195211) (lf 3195211))) (node (node (lf 14295408787) (lf 15301640232) (lf 14295408787) (lf 14295408787)) (node (lf 42336097181763) (lf 14630764634) (lf 42336097181763) (lf 42336097181763)) (node (lf 16175128805) (lf 1103500666297057306) (lf 16175128805) (lf 16175128805)) (node (lf 3359103) (lf 828753600833699860) (lf 3359103) (lf 3359103))) (node (node (lf 6375596055) (lf 7379562415175108132908) (lf 6375596055) (lf 6375596055)) (node (lf 981896882577490058) (lf 963880279876485192) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023543) (lf 138004682555430) (lf 2023543) (lf 2023543)) (node (lf 9060728884) (lf 12348604448) (lf 9060728884) (lf 9060728884)))) (node (node (node (lf 1597587) (lf 864776894657396764) (lf 130856783380574) (lf 1597587)) (node (lf 11068262641749675245580) (lf 1117004865827602484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 65427317907527) (lf 1130494775062216712) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162395) (lf 8191020976244990836744) (lf 3162395) (lf 3162395))) (node (node (lf 253969) (lf 8486421093999130017820) (lf 253969) (lf 253969)) (node (lf 1107986675685277862) (lf 112163071557696) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825364451415) (lf 1103489670777962516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424599) (lf 7969660049559096819724) (lf 3424599) (lf 3424599))) (node (node (lf 12349243528) (lf 1080976068271767592) (lf 12349243528) (lf 12349243528)) (node (lf 112713432342661) (lf 7896107289032050409536) (lf 112713432342661) (lf 112713432342661)) (node (lf 199018786078794) (lf 138001863180320) (lf 199018786078794) (lf 199018786078794)) (node (lf 1116978478555529244) (lf 107756703186966) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 8412679180088710447180) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577650871) (lf 134701986136112) (lf 16577650871) (lf 16577650871)) (node (lf 14227767307) (lf 747687702794911780) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 11074084997) (lf 774704904928591900) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 1117012562409111604) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 1130522262853320712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3457321) (lf 909801896485847048) (lf 3457321) (lf 3457321))) (node (node (lf 1187857) (lf 900814488306286632) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 13422641224) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 137999849668630) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 738667309400621068) (lf 3506533) (lf 3506533))) (node (node (lf 711654513434574986) (lf 125352782102568) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12027664488512367419458) (lf 8486457142587358347328) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1974385) (lf 1130500274499485732) (lf 1974385) (lf 1974385)) (node (lf 94561490010123) (lf 107756837699606) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 88255274414894044026257412) (lf 9150666019036560490540) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7583948873) (lf 981901274113589332) (lf 7583948873) (lf 7583948873)) (node (lf 1941725) (lf 134703731900490) (lf 1941725) (lf 1941725)) (node (lf 16643981323) (lf 8191327236412815376420) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 1188989886728839172) (lf 85770363109404) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 91882494582086001678942224) (lf 12214681654) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762026697) (lf 1130494775330652172) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424567) (lf 7231916385199915925512) (lf 3424567) (lf 3424567))) (node (node (lf 1543675923) (lf 119852807651368) (lf 1543675923) (lf 1543675923)) (node (lf 106115624272048) (lf 14227947604) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789605) (lf 16443621398) (lf 15369789605) (lf 15369789605)) (node (lf 3482023) (lf 999876089399001100) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 94566456131628) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490495625) (lf 8855473088855513284672) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 1103478676869480486) (lf 2007251) (lf 2007251)) (node (lf 109960223064116) (lf 8191327230915257237530) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 10847144912193109426215) (lf 15301640244) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14295916691) (lf 9150611998930776129622) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935)) (node (lf 109960223342664) (lf 8191327237512327004198) (lf 109960223342664) (lf 109960223342664))))) (node (node (node (node (lf 1106053) (lf 119855828156506) (lf 130854635896894) (lf 1106053)) (node (lf 11544125578) (lf 981894675969933364) (lf 11544125578) (lf 11544125578)) (node (lf 119311307415701) (lf 1103458883646619656) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 1130525566756962392) (lf 3293455) (lf 3293455))) (node (node (lf 95118293082253) (lf 7822284264148849655836) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557072917) (lf 8486466144289054965814) (lf 3557072917) (lf 3557072917)) (node (lf 14832853197) (lf 137998641659924) (lf 14832853197) (lf 14832853197)) (node (lf 3490125) (lf 666609712141336588) (lf 3490125) (lf 3490125))) (node (node (lf 14295408773) (lf 16643981352) (lf 14295408773) (lf 14295408773)) (node (lf 55530505183301) (lf 15301853284) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175128777) (lf 134701180551200) (lf 16175128777) (lf 16175128777)) (node (lf 3473791) (lf 792714902975676436) (lf 3473791) (lf 3473791))) (node (node (lf 14966841503) (lf 8855301941074556616748) (lf 14966841503) (lf 14966841503)) (node (lf 5167996941) (lf 9150566955237920948296) (lf 5167996941) (lf 5167996941)) (node (lf 8121147447) (lf 1130507971483648042) (lf 8121147447) (lf 8121147447)) (node (lf 864791188308672523) (lf 999903577189629984) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 872488965) (lf 85769020833820) (lf 8191327250706466537534) (lf 872488965)) (node (lf 95119232770189) (lf 1035944469373550644) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1130500272620437512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211553) (lf 74771488489480) (lf 3211553) (lf 3211553))) (node (node (lf 647215) (lf 8855392004271011168284) (lf 647215) (lf 647215)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (node (lf 1004422578034032798) (lf 1130514567077117972) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391835) (lf 130851279126540) (lf 3391835) (lf 3391835))) (node (node (lf 14497022088) (lf 1026937269984591912) (lf 14497022088) (lf 14497022088)) (node (lf 125908377247941) (lf 900825485704495168) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 138002265882656) (lf 16175177957) (lf 16175177957)) (node (lf 3489988619) (lf 90164651393046) (lf 3489988619) (lf 3489988619))) (node (node (lf 12013887651) (lf 9150548925446248644652) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 1103500667773452336) (lf 25233924214) (lf 25233924214)) (node (lf 14630469643) (lf 792723699068698660) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 13221601413) (lf 10469408796) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1117018059967332404) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 138004682309640) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522861) (lf 828752500516749320) (lf 3522861) (lf 3522861))) (node (node (lf 139277) (lf 981879282806915112) (lf 139277) (lf 139277)) (node (lf 11732696719070564040734) (lf 116561923440716) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504023779) (lf 16443179030) (lf 15504023779) (lf 15504023779)) (node (lf 3457383) (lf 828755799320117260) (lf 3457383) (lf 3457383))) (node (node (lf 981871590588432522) (lf 11543150636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 954868682575216704) (lf 1646665) (lf 1646665)) (node (lf 16175194289) (lf 1130507971080994852) (lf 16175194289) (lf 16175194289)) (node (lf 918828887084204043) (lf 999917870841004054) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 125355869642914) (lf 900819985864507444) (lf 125355869642914) (lf 125355869642914)) (node (lf 925773) (lf 8855473099850629562452) (lf 925773) (lf 925773)) (node (lf 1720444884563509310) (lf 134705074077790) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 1138814) (lf 792724798580326438) (lf 1138814) (lf 1138814)))) (node (node (node (lf 900799099506311300) (lf 8412535038512355262492) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 8855301946572114755638) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117012018962530504) (lf 134702523580428) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3547567) (lf 882806691161735176) (lf 3547567) (lf 3547567))) (node (node (lf 5570256915) (lf 136347495333928) (lf 5570256915) (lf 5570256915)) (node (lf 1597507) (lf 119861129461846) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1103472078994309146) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506547) (lf 6125012668180596998164) (lf 3506547) (lf 3506547))) (node (node (lf 120956816408716) (lf 105564659515436) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829040083011) (lf 8043699260418551283784) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 1130507971215212582) (lf 2023635) (lf 2023635)) (node (lf 116553870114827) (lf 90164651393056) (lf 116553870114827) (lf 116553870114827))) (node (node (lf 126455045701766) (lf 16643981364) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569923) (lf 117656200757334) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 1103500669115629636) (lf 3383707) (lf 3383707)) (node (lf 1026932871938015243) (lf 130853292785706) (lf 1026932871938015243) (lf 1026932871938015243))))) (node (node (node (node (lf 1597573) (lf 1080990363466727526) (lf 999906881764573252) (lf 1597573)) (node (lf 26941055131685) (lf 1117002666804314164) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 134699301388296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227925) (lf 138004683014238) (lf 3227925) (lf 3227925))) (node (node (lf 112710479093893) (lf 864776897476165660) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 9150566945342316298294) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1130494775867523092) (lf 14832738461) (lf 14832738461)) (node (lf 3342673) (lf 6124985642184786214924) (lf 3342673) (lf 3342673))) (node (node (lf 1252047977422446610) (lf 954868679756480552) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 97926681079912863791333380) (lf 16107044970) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711983305) (lf 134701583253536) (lf 16711983305) (lf 16711983305)) (node (lf 112159246352395) (lf 999900282278887444) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 1335331) (lf 8412616112101741101100) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 109959619362888) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 1130514568553513002) (lf 7986798679) (lf 7986798679)) (node (lf 1080963975187660854) (lf 118753161953312) (lf 1080963975187660854) (lf 1080963975187660854)))) (node (node (node (lf 1409392645) (lf 6715389547731715719196) (lf 8191327254005001420868) (lf 1409392645)) (node (lf 130304007577741) (lf 981902372551442484) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568621101266) (lf 1130507969201946632) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3309861) (lf 7231817306008113594376) (lf 3309861) (lf 3309861))) (node (node (lf 1302673) (lf 9150611967044938924060) (lf 1302673) (lf 1302673)) (node (lf 532533) (lf 136352327729216) (lf 532533) (lf 532533)) (node (lf 1004422578034032798) (lf 134706147524628) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3318163) (lf 7969687071156861091852) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 981902372551442472) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172896167502018) (lf 7896125303430559924288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676909) (lf 138003608223776) (lf 15906676909) (lf 15906676909)) (node (lf 112159246352424) (lf 972868784883023894) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 55528088969251) (lf 8855464070661142249516) (lf 55528088969251) (lf 55528088969251)) (node (lf 5302214727) (lf 8855473095452583051340) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 134706147754032) (lf 16712130745) (lf 16712130745)) (node (lf 15436144742) (lf 972878685588357156) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 7231862348606289805445) (lf 954848888547082268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120901705) (lf 137998104707084) (lf 8120901705) (lf 8120901705)) (node (lf 3260721) (lf 8191093033839028895752) (lf 3260721) (lf 3260721))) (node (node (lf 3288604689) (lf 94566456066088) (lf 3288604689) (lf 3288604689)) (node (lf 12886466718) (lf 126457528238156) (lf 12886466718) (lf 12886466718)) (node (lf 15504007331) (lf 134703328296982) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 882806691430170636) (lf 3457387) (lf 3457387))) (node (node (lf 2214830107) (lf 954857684640104492) (lf 2214830107) (lf 2214830107)) (node (lf 5973286983) (lf 963875880487796800) (lf 5973286983) (lf 5973286983)) (node (lf 974931) (lf 1103492970386636836) (lf 974931) (lf 974931)) (node (lf 1080958477629521964) (lf 84667093221402) (lf 1080958477629521964) (lf 1080958477629521964))) (node (node (lf 125355869642884) (lf 1116992771199516724) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 1117009264277127252) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 1103489673596534846) (lf 3195139) (lf 3195139)) (node (lf 981890281211904064) (lf 101166210400294) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 614411) (lf 112160655638556) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 900819988146356278) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558297154224275482) (lf 134699570216972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342661) (lf 999900281473581064) (lf 3342661) (lf 3342661))) (node (node (lf 12013756563) (lf 963870381587218472) (lf 12013756563) (lf 12013756563)) (node (lf 6644359235) (lf 131955757547606) (lf 6644359235) (lf 6644359235)) (node (lf 1612353544697692230) (lf 1130500273828397082) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3424633) (lf 7969687075554907602964) (lf 3424633) (lf 3424633))) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 7896161336625625464904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 137999849930790) (lf 2056371) (lf 2056371)) (node (lf 125353386082356) (lf 91264163037216) (lf 125353386082356) (lf 125353386082356))) (node (node (lf 22542605918217) (lf 954868679756480564) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369477) (lf 8486529214475047567450) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260681) (lf 134703730999366) (lf 3260681) (lf 3260681)) (node (lf 963886874261880843) (lf 101166881488944) (lf 963886874261880843) (lf 963886874261880843)))))))
set_option maxRecDepth 524288 in
private def p33613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb942f282dd0c8a0a6c0f450b9a19a17c410e8237047636a46e0807d049a44240be81970326387c6788d151a86272c06f80b90c26179432290b91b1e43b486489c705ca0a6c16e50ed8402315c6ee911521d926ce4d98640a22b049c6a1815b198142e603181a9217207d2889c1870239444628981daa21f09b483b81e8a21b1c243205109a19a17c411d82e305be43e615a82f4a19b4334061910ca19b323c6a180d300f244246d490f9221a031c0cb81931c3e33c468a815d01e6272c86690ed0172094c6c781f50536178608e86250bc218c40a1510d8be2443488350f98be2441c87c910da1ba0b7a87ccc8f0be2350c01690e71a2a05748848da90b8e09240d48d8f04a600c406990cd00f2171406581970722387c6788e13139603cc23d90f8a2171c2c3185109991e17c48838d4301a6433403c821d0b8a08c410d8d6b005a00c402090e71a2a057404686050bba18bc88482df0196065c1c88e1f19e2384c079847b028944262f890dd220f171c123824b2207021488151018be2171c05d80bf05be09dc8808247220b092c881c1ab043544062f880bf05be09dc6e082e51346030405d821d0b8a026c072838d1a860bd462b8e13219a0a9c03f8d8f049e08044e84dfd8b8a0e847058dfd05f20d6487d8e1f21ff0f1425d50fd8e121a0287dc3bb031602e430985e50d0a12941a750f9828a18c42f090f78c2202e22f8c5f11bb943b607990eca1eb0b7c06682e5076e43ce0ce80b9217a18d2878c5c521df020c0a949c98afe15cc03182af139117c62f88dc105d643ae16f90e9817e09fa2f8d0db1b5217c410f8d6b0446323c02a8081049a17146a190cd21d2315c8758159014a02fc4d1815305360a9c68a8cf11b1e03cc872c1a721c943ae06f90cd049a01f487581970326387c6788d15139603cc05c90ed8c22184c2f085e50c62189c0a284a5023d43ae126807d05c60b7c15382e5079e363a874c0550102172407281d5014a00b4093817521cf064c86043cf8402037c866819d0c6a18e431d85dd0bca17a430785fd0cbe02e403883cf04e54396100811d21c707a431490e18dca191a86bc11d00d226e631189b38e1217e230ec70b0c3917c64dc8ddd05d637044d988cb0be2075c6b581fd1b1e0a9c17149b985be26ce4d990d7137126ce2e2857d0ae6065c70f8cf11c16112421889b2a1bf1c4437849b98afa15cc0cb8e1f19e226e470550dd85d637724dcc449086226e286dc085042d41be043906ea1b317ac32450d7832e129c70f50d581be350a869c71321a31c3436d50cf8c9202e42f5861683bf43346a141d783ae00740ef50cd830233c2865c0b3138f069c0f445f18be227244e350c984da431e05c8659217b1c2430749d181c609b432c85dd0c1e02e41dd8e0a939f014c05249cb8786382a4e4c0c705c5271e2f882dd05c6065c70f89c718ae27246ee82eb1b8208041018d8f0ec635aa4e4c5c511be129c46b49c79bba350c70f812d0986386a4d1c0bf05c526860318763835207d23b0c06113a117c62f890bd0b8237722fbc063035207da2f8d0bd059617dc4e985f106e214742898c571bba273c4e388dd054e16646c785d504021bb638b85510be717cc37645f18bee274c4e590bd059626843b08c570ec6143c4e384d10b32268c36a85f10e2a17524d1c36109fd1d8e1ec89ce8ec31d843b189d08bef42f422582cb218a431c2fb85931392143c4d149d180ee04b405f80e9139b0bd416f49a3a19227423b1c5c70af615ac027805109ed17de16590bd0896431486389a3139a1d8c2e385b50df617dc36890cb13a2143c4e484d109fe0d8462b83590ab637f4074805100ed432e85e844b0596431486390c987b2268a863c9cd08960dc428e851318ae27444e488df0b2613442da86fb0dfe17dc2f886d10dd614041008550a18b164485585d4a17b42f42b9856b0572170a861c01f0062075285ed0bd2186268470d835f1c15430e28f898aa183171485fc08302ad42f616590bb931a41562c89054a1730a9c6ee50b78b2216da85ac70f0bee1bec2db50b381960b7a858c58d0656126c20d41b58b1a11942e141b3836606d42c35085893e4212857c4070d5216e42fac5f50e0942ae855870ea15b16442eb46658e1a1992855c5f70df616e2854c59f069610d2853c19705bd42962d48589056e170a851c5910b7142861348550a13f06bc019509d8b3a175a84dc7110cd9426608a8174a12f16341f48467093a045420e5095857e2592849c3e3080d424624b85d08deb1bd42b346a58e021a9235ac7110d69423e35a87110df5423621a908b8d421aae38886aaa1130bcc843c27d0199421604c8176a10715ec2b6905ea103126c29e8337075541fe37f87010d8141f6227907b87c2101283cc01b005e0d0283bc6410e12196283ac68720e71b943145071818a032401941af835a06bc2c3506f878a0e42836c5a7096941ae1e480cca0d301840748076a0cf0184832c36f00ed418e34087090d31111e2b9844315f911062238577088112e6625847b18a512d625c80cb096941862be856f20bf127c2e8505d8b6e139482dc6fd0d931c3436450598b0a15dc0c982aca0af0de424050558b6e1754829c6fb20a31c44387504f820205425e4c45508b62f22826c5970b71412e1f683ef0065412625283e508f9411e22a845f165d) (ReplayFast.packedGroup 6 0x8cc3148cfd224a1b9412982118ca608425a8c5c9020a05d44458cf50b9204140a98d03056a15ac2be91a3083a066c5a88a08a34704148c58cf501be054c681829b122604b46619165184645fc01c82030402188c67c8cfb0e12015415381a90bf2196468281d500d60944174821d07b209c25a8c10716a1456e04080e70476456a8cac0cb217b1524678464f8dde193a3e1c3610ec702e485e806a8d6f006c02586a382f60552223c12705e1054e223815319850a8e68884c719e9054e22387c7236e468c55d82cb0b8a0a8c445815302aa02fc065801b01f20bcc6638c9102c633c462f854904f20292151c4470b8a2c2459182a301f243040ca84a719d90a8e2238a6f164616742e4856b0afa0a8c20e86a30f862c82351c5c516122c8c2328afd096a4652151c447236e468c55d82cb1226172457782a319b227cc15d82f302f62c8422d8ce9025a30840ff8ccb047619b6162898685472bbc4f9844714de2c8c2ce91b723462aec14482a319b219b415d871116421bec22d85b8888f29bc591859d0b8a2c248db91a315760b2c14f86a305e20aec4f98b210ec6111c3e18aef07c6116c2dc86fd0e1a1adc8dfc4a708fd1f0e59185c5161217242b5857d083a425c2258afd0b720f9425786fd236211fa223c7c30f8e17145848b230afa222c0a98155032a00b40fa8c9f1b16041c2578aef15fa119c2234763a36e468c55d82cb0d461f1c53782f313e60a7c3e189130b9215ac2be8cfb192605d43b1888b03ea33e48c58107003a071c0738aef1622029c19b84208d4746dc8d18abb05961a8c59091bd85760bc2351ca6f16461674351845b237a2bba351c1050b8a2c242dc86fd0e1a1a8c8de909315dd46f608a91bb93e60b1c44545f58bea1aa28dbd1b71a0a37148de85c90ad615f48dd8deb083a2bbc2b9857d089a111457e51bb8b8a37145848b23094e37bc25a846d23760af28dec5c516122c8c2be80f9218206546f784af0256111a8ddd1bb1b8946de8db82dd237717145848b2305761c3c59051b38b9202fc8d9827ea3730bac16e470f8e1e42da8dbc2e30326340a8dac0830b8a055c0a985c9005a006c07c81d5236708ec0bd51b18e1a1ada856c4a70bad1c3e37d87110e1e129c856507f899241fc2dc46ff8e021bfa8d7c617017146b635886c50e3146ae38686a2a353086c6cb51a3a3462c8a8d3ccfb1a0a15fc2b98cc305660a7c53751a585d6340a8d1c2cf14dd46862a78544a33f166c25485d6a33b020c10b519b83260b8a8ccd17f1985273604185c5139942ee04185c5006e00e463d8cad139b03e40b5815493231c4438790ac84cf42ec12c8267139912e625c8c2284cf42ec86d82590b8a15cc2be817d0326065c89282f505ba112414d89911b9a376413388df11ae12bc46a42678786096c1338cd91a0610c4079916c932317144cd8993132212bc6ec513f849a093c6b650cd9b4a367489f818f2199465e1e18d7ea32b12bc676519381f2439a8c8c0cb231f142c2a6518d835207524e7c0bf0186273a8c5d18b231a316c0ad8c62a31b058c0ae8c92a317325c67a816118cd42ee8c582cb2176262a8c5c2bb05720b728c4cc27098a314a8c3c5450a9a153c1db912ea30b0b8c15a82dea30734dc0c08ce4a2cb4594661817f198d4606690818119a545fe08e80f301de324a876c085042e086c10e819f21d945f605c9131a262271a8bdc6f90c8945e608e8cd2a2ef07f41008c2aa2eb08ac1118d4aa2e718e48b8c6f90bf9458e1009162a2df037c68e514182b206722f2c5e5228145b605c9133024945ae07180b8a2d3032c171516781be036c61351658302061c67a5163807201a28b0c70b0c0d431e863826ea2bf0a6c4e3515d89ca437e2b390df0d8d456e02a80a4a2b31c2c3285131a26219128abc60f0e1218128aac0570151454e06a822b04dd449e040804b014917be2e4804b009a05e22f5c68b017217bc30c45dd8c8219242ee85eb0bf21a2489351518c2602e2893d12700d9453e37c8684a29b08dc10b514b833e086a8a4c1a703d5451e17e843106a94516016821aa28707a44e3819f0436364a8a0c627023944fe07680f321ce33f289ec06900060472897d12f017144ee046826d2273181c385865aa26f44cc05c45e98bd202e289ac6f90c4d44ce31391318df2184a2f4c5e90c2944be30b8271225b17ac330512ba252344c0c78cc2a253061c0c58ceca24f001c1a8512580f601f467e512381c64322890c7090c45447e0708d22a23b00ec06c911b80d2446605c90bda17a17e2866c431024942e603182a703e9377605f89cc8be3171c2f890cd010242e40ef8ddd048a445e0d8821a9bbb077c86a8ddca2030b940ce50d585d6386e15382dc83bf42e46b590cd2202363c0ef81ff18ae0184025807706e2350c2638e1a83bf077c86a50dd85360b9488750d5a17235ac6c781a1219a020488085f121aa37041198da900fa094c88a90dd05c60b7c14d82eb03d2191437c89c90c2603341db80b8a1bb17c486682331b52094c03e81971c3e272c05c86130bca19144e3829b21b944560708d42a1bb437416e51098c8e17a62f486290239435685c8d6b1b1e068486680810be208742e38259048a086c01690e71a2a01ec88490d521d9442686680810436008c88083b7139603340cb8e1ea1db093c05c90c90c26)) (q (ReplayFast.packedGroup 6 0x15346d4460b81b20b340be860b21ae093c1298cff23de33f2305c2cd040207fc8d18cfe8c0f0b340ac817d19f6178603d80f30bc10dde01e806a859b05f406580c30b8a15fc2b98193032a0ddc3cb82cd0c0e0acc8f38d771b16347490491471ada467410d821d005a00c40aa839102b2360c03f91e505d2484c6b8921123de1b94637860b0119479690491e7033a46dc31d91e50dca327c30589cd011a31ba303d1e10c0e485c9029202a42f01f490752038c0e480c8f0920f898a3482903c255049a36aa901c607032605f406e9203017209542628d2aa4070b343cb817d0b8a184c30a86f90dca189c0919211221312a45874607a3c20b343cb8195032605f405f80c30b8a37bc69f8da501b201f412a86070172183c30987090df2181431a86272406047417282e901da000c0778dbd02aa32f413f8159139a08740468c8a8c0f06541dd8e06859b0b340ca83771b16464470f42cd86ee064c0be80cb0186171488491e71aee34748cb9209228e35b48ce821b043a00b401881ab02aa0e446a381591b0601fc166870b0c0e023463791ef1ae20ba4128820321910b36308863701720b340ce514786ee465c3cb81931aee479c0be80cb00fa095405c86130df21a149038d831b1e153427c91471afd482601b803918de273464f520786ee465c3cb80cb018617141c88d7f05ee0c04218834f06ba35ea884d109240b46444e55109832644248c88df0a213478488491911b51442688486850df2184c0be807d04aa037405c51ff85d209ca884d10923c20a6c3cb8195032605f406580c7018617142b9857d03ea00b401881550722056469b8de71b3e036403e82550172183c3848635033a380422482cf08622c0a884c29b0f2e031c0fd84f9228e46447054ccb89f207da3cbc377199e46446784377832a064c0be80cb06ee44246638cdd19da036412b92050f2e481c05c86130df2191464881ff1996477466981a703e2452e27c854d19e1324606189c703d2452c66947978326442466e8257198e03641bb857f0ae6078415982f319aa0804174879719214426032910923fe03648b38d22a3ff44241bb81930afe15cc0f082b3032a05f40659209040207fc6de8d4f23fe1b949089212a4130ddc0be920f04ae435a8fcc0c3138e07a489ed14b1a41435e89e86bf0c9207a4007800521ad44261bb819502fa030c904920f04ae44248fc913d0d7e19244e381e92296369289ec6010c5644f2884d209241e095c1bb817d01b2034463389cd23de325c69080ef2212271a8fcd209241e095c1bb817d0196485c37286150c8e07a40f7800b23f1485e1bb921124120ddc0c9857f0ae6078415985c51201483e1bb81930afe15cc0f082b3032a05f42e290bb1a5637bc06c80690bf217fc38486e50c46484409184a91541482605f9209050a07fc06e8377032615fc2b981e1056606540be80cb241e47fc3729213032a48442ab8e1ea42b155c6a152138b8a29a2908c62902fa1294091520fa416483c2628d66a41307fc06e80cb05ca482490592111a96467413c85491ad548460ca920fa3ba48362628da4a41734848ee8d18a4130ddc0ca817d019647fc37286290c76480c8f58d42a40705f406185c5023a0674076920286ef06540c98377053e46566959101898a37ba1bbc193198e337406c825706ee0bcc8d9820105d21e8c648ccc703263374174819519da48140be80b90c1e1c2432c82730a9e46521bbd10118be00dc0ca8ced240a064c66e8257198e03640be92070172184438585df0c1e1c2431a85f90c0a04ec10880bf0186171403481e306ee05540ac819d011a0b9410e827e86ef331c06580c30b8a00bc07680f9072200546488ce506ee058c0475101832a33b4902819319ba095c66380d902fa481c05c860f0e1218d42fc89cd192200e403481ff199644048ad520780fa01e466991ef18bd48161e18ce2a40705640aa5201877a02e28d9cdab053e3352880c15902fa332c6639101236547fe12981a700fa185432380b903e213e42a689cb1c3d47f6079818700fa0a7c2f051fba26a18ca32ac6bf0ca9440e2ab85449a9f353c8818d92a3f302e427c854d139547760d591dca3ef0e446da467d8df219f28fac1ab048d1a2e33a868aa3e7039c8f78d6d04aa35dc6c782eb23e3155c14251ef810208cc10b51ed876e363c8f5c5570a91455e8ab80b8a3d3015411b81ab03a9479e06c8d1ca3cb03bc667517f8b8a45fc08e808301da05528f1c17d21e245928f0c085222d477e073827ea3bb02141188218a3b706a485c51d980b246328ebc0d123ad326e01b80391936316c8ad8ca6a3af02348eac06b23a745c430451d181e604728e7c3e5094a11fa8e6c19305bd472e1f18404a39301f410751c7a18203e40bd46a3810617242e2801b00b201543514211842227ca8e2c5c704360922108c153042201948e082b523870afc55d51c18afe15cc0979193055946de06c8181033a047489a8638a34f171425a42a38d3e19d4306421185460844649812b1a05468e67c8b5181ce08ec13f4211a2ca2d4467f85c9020a05d46818153056a222c8c5915b19f2039c040829b234634148d38cc3222e09fc8bf8cfd224a0874314825503461b9410851a396a233fc2e4810502ea340c0a982b51116462c8ad8cf901ce0a6c1538cfb198609fc0d0917f043a) (ReplayFast.packedGroup 6 0x19120f7c65303dd324e0ff8201053e095c0be80cb1a46482c0d382d50ce21be432281f12412350a323c1e30c8e34aa4a5c0cb23d51e5e12780cb0a9a152427c854f03d6194e83b82728c8f078c4a58d3f0c56182c16680cb19ea191c3298797049e094c6918d211a86436c13c85488f2f032c0618d2705d6348c06d8d430a9a152427c854f04e6197437c864503d6452489e4647817e08046938d2305d61e5a315c1e3059a191c4a5862b19e9252e0cb8d2a8c570b9430581e3017e18ac1008d230f2f4854142462b83c6191c69f82e50c16032c06185c90b8a15fc2b985c70ca60acc3158797049e094c8d98d97043647bc0188c7b07220ec46f3839708f624b23cbd1a900f605f406580dd077a02e430986f90c8a07ac27c854d1be11bce38686f30acd18ae8d4817d0f2e18ac0f447978196030c2e485c50b8e093c1298dab1b2e086c8f7803118f60e441d88de7072e23f2329c0f30c16078c2e485c50b8e0b7414d86531a6e11ec3cb824f04a6348c69091ef18ce0ec41cb892c8f2f05f48fc862b8c921afc31591d08ca705f406580c30b8a0e4469980310862086c0928d210c52094c87089c68c8f0b9430581e3059a33d403d829f04ae05f405f91d10c521b94323865323f208040ff8d23241609fc32fc1a70f2d185e37c862723a1182e0f18d1c8c0f171490982cf161d096e2e28ab483c7181c0cb825b03c60f3e2628d8a83c7065c06c82cd02fa032c06185c50c16468c30b86390c761be437285e30bfa189c30a865f079e01a410081e503c633fc6de807b01e602e400a83c105ee47da1e7c0d902fa0004001811f079e08040f292011b790f3e1e78dbd086236c21e7c037000200d406c80cb049e324c13981590a9e15241e74617a346065c06c817d033a056430b86230e1217e432c894b00d200d401b86611927032c05f80c3049e09b4139821d0a9e02942a48c8e9297065c1008661898a36f230bc17d01b20674305829b05ba468c17a8197059a185c1008cff1b7a056c2618ca7025636e230bc17d01b20674305829b05ba468c17a8197059a324c03d80f323e6047c32e866112961be435f8dbd0bfa185c1278071079a02e2649cd130986252c688811f01de04ac64951f382b2065c0be80f302b6057408f894b1b7a322c65e824f04da273e10e89ce9297171425284a91295468e305829b032e46e488cc4c51bb1182e166817d240a446467f8d0305d6182a88cc17d240a036407991d1236e188c314815902ba1c24372860b0bf2191c8f291a305d644628f2c1ff007601a288ccc7922b6354a303c25b01b20b340be8607223248148f28d051b5603cc8e891b70c4605640ae870923e631ec2fc806b22b600ec6ab51e582fa181c88c920504b6095c9089203059a02fc67f91e50505484688c817d0c0e481412d82cd0196484467f860b04f2152468a521182fa095c901d1d10c4e451e37c867105a9446630382cd0332096c06c817d19f635dc07991d1223246dc3138c6f02b2056c37c8c9f0ce2273c9018d6d04aa0b52303c2cd0332096c3038cfb02be451a901c21d23de08dc6b88d4704a2080c01d826d23db01a48b8865ca28f0b3467d817d0c6544661668cfb02fa0574319c0f300f618cc0a14607859a066406c817d0b8a0a7c68280f30c0e05640ce91ed0c71181e166829f1a0a01ec8d480d902fa02fc06191f3240600d401b803b007a31ec6ab8de1014a029c8ad821d074246cc6f38201049e0ee4864425b81b20b340be80bf01860b9412d829b05ba181c14f8d0500f6451c8f991a9240600d401b803b007a31ec6ab8de1014e456c1d091b31bce080412783b9223201c2901c2cd1a0a03cc03d80d90196030c2e2806b0bf21c242ed801505ee0e446f382fd1bc946a6061819f034e46a28a3c2cd05360b7414f8d0501e606640be85c5096a109408f86230e1217e48a391f386c237928a3c5c9059a05dc0ac829b05ba0a7c6828199094603640358071007608048a391b28c67171431991ed8df2189c08f9197884a12d2303c2e504b60a6c16e82cd02fa172467d8d7700f603cc1678d750c0e05640ba8143022a04ac3198af51b0e1be4313844d023d181e0cd889084b70b9406c82cd02fa02fc303860b19f601ec8e886230c521c2437286050bf218548cb80b904b6351c01d8069040635c46ba827f23e608749018c6e84b7036405f80c304b601a401a803718de456c0528d71046e44fa12dc2cd19f601ec17280d9017e096c6b8915b04fe31bc10e80372405465e8cb8d8b032e35dc17491ed1ae1182e166817d017e48143058cff050a47962ab8d148c1705f4902860b01b2474431186290e121b942fc864723ca31d48d1803703fe01a2902c0d90402093c86b51e582fa474431486e50c8e188c38485f901b2032c8f2920500d2001401d91e703da482627c854ca40b02fc0ff82850aae479a901c15d0119479e6d491dd1ad547960be91d10c521b94329807b017e069c129827f0f2f0874107460b82fa02fc30591d10c4618a438486e50bf2191c3cb820103fe468c1428b510aae35aa8d1c0cb1a9e069c12981f109f215346e0460785ca0b342e481770c0e182c03d85c9059a05dc0be860b23a2189c37c863301e605640a15147a3de2d446b38d4b032e47f46ab479781b205f406590d700d2093c12980050076353c0f691ef09f2))) (q (q (ReplayFast.packedGroup 6 0x272c0c5807b0172183c38486050281271e01b80908283021c03d81e30b8a36a410b821b043a00c40d5838f1ad60e4c6fe803b0122323a09ec9c7040237441758db481571714055813d010e0f1c1c683911c0e0e4c17b83011bf20d7409fc3bb01ba15242a6854f09f20f748318212827b02ac70783b9027e04f46d2814102fe34fa6a5c20104e641dc4e341418a9a13e40558e0f03c6352c6f782e30282381c8c8c3b905fa084a6a5c54d09f20ee406e807b04aa02e430886130e161be431886510d0a19c4703821386c20d4209ec5490a9e02ac06e807b03c6171c0429117042e086c6c5821d004606ac0668d6704f607fc6de824b049e431c04b813d105904fe0558e0f018a030470382fd06c2352c6f7813f1b4a44a41094641938e19042ee917d8e1213e432c92010a89084e0f182df05c60d840558e0f05fa0ee406e807b02820d4427c85450a9e084c1268dbd22ab0bac6ec4213877202e430786110e121c2c34c86510425050614d86870dca18a48e88c6a827f078c171829b01ba01ec88b821b1b16067c0d58d6703fe00ec03685f90e12176c00a8141027e45f26a5c0ab1c0e0d8417e80c1018a0ee406e807b0312352c6d282550172183c30886130e121c2c37c86990ca21a141a884f90a8a153c109c3dd07260de41ca8397042637e464590fb843a45526a5d1170436362c0d582571a96359a872c221041d346668c80b89a671c24665c69907b902ae05581e30b9217142e38ccb1a6615242a690bd010e0e341c88031004a007c18080cd076a026c073850f0a2e07648fb8361094e2b5285ec47b098a34da6aec1e305c60a6c6da850b049a43946c149c9a10e0bac4e44d3388f60f1c70084a72321332e23d818b00f6078c2e28ccb0a921534699808723e60e446cb8d9d004a0bdc16f908721f6364c285913e9a67078c6f38d9f05be03741de8085222e085c6c182791b6a08048764ccb80f604ec2e480c5076e0f1c6f38d9f01ba445c10d8d83035635840ff90ed1b6a47bc6428d3702ee057441640ab8596078c2e485c50b8e46cc10582550156021c1e3838d072215242a68031004a007c17b83010a9e03341da80cf0136039c28781d921f6357469990bd1b6102ae8d9825508f6062c03d8c6b01e603741de80b90c22184c38586f90c621944342814324260ef406280c9018238041b08ccb0156083a8d9c47b031601ec2e292032366021c1e380250721485e6428247199f088c66752138a9a13e47009211877a0d842528352a417000c0354ccb833e004c0d383511996360a055c1590b92171c10e920b014a02ac02b83aaa41717242e383b1190a022c2538ae6a36711ec0c5807b240647cc8d98d9ca4070ef48a38e00a403153c13951f9804a03328fbcde51aba36c4133c21f04cd45f603d83b923ee3694129917ca3ef0ee41ba807b027617242e390ed1b7a47bc64583b102ee0e5c4184ddd81ce37728f9c085043600c42e283c7072146ce1e1847b00f6078c2e485c50b8e46cc8a3cd9f010a445c06e9146a367021c1e3838d072200c417b8301076a46cc87dc07b01ba0d8487d51b384a2033410d80e71b25451e10d83611b0606ac12b8d611a9702e40ff803b1a33184c8b8806c83c703740f14ca79c3e10c467841e3994e078c7054c9b800e01aa30cc619017131ae676847b19c918ce37c85e2859b44f46f84265877a381a0f1cca703c6065c16685f10331078e0f18ca71be1078e0f18ca7228d078e0f191e104ca18cc13282cd03c6478489283bb02fa329c89e80b90c221c2c328863118d6050a319cd210c664832635c011001e083c10e83612365273e01d806a84cb056416681e323c244941dd817d194e44f405c86150dca19cc308870b0ca2099412c91f31a3247dc002803b1936352c63589cf041d47de16681e323c244941dd817d194e44f43e14d1982ba348468c81a3044e083a8f9c15903c6478489e82cd02fa02fc06381a922b607dc0fa918b0536016416a82e5050a143c0ed51b3859a078c8f09125077605f4653913d0172185437286730c261be43428265017e031c1a884f9235307ec13f829b05ca0b528d1c01d03ed46462be84a30ae611242e28b0f160611ec8a5c43119c9451e1668d148c670b340f191e119fa05f43198cd2a27b09546d450e1853607d2338c2550022004c0a4837d0429099613281e323223702132c1e3232209946a14617886245b2132c0cb21c215242f8913d21c2078c06585490be20bcc8a3826523c2324c2e38df1199e09140d481e3059a34540be80c703ea0a6c16a8cf10c2e19c2132c26304ca24128a3c0cb21c215242f882f3157a44f61748df0a1c3171c653855aa19f382c1df8e12a17b00ec10180690bfa1be432e826f23fe087c6cb4d118c1e02e2667c2e912ed329e8c881e29927481c1288d96879f0f3c68e4c91834e191a329c94b19fd182e6c782571be1078e0f1860b19da13146634647a19e07aa305c1e3199e182c100864719a918ae2b9850c8c17078c0cb8cdd198e032c30582e90c563352305c1e3199e194c0cb8cdd04ae032c305914b03d5194e061819f034e086c669460b83c6065c66e8ccf198e036430582570196190438486590ca646cc139854f2179194e0f18647819618ae8f58cf08c17095c0be86531921078e0be81e30c1618ac3238257053e324c8fc8653a28e) (ReplayFast.packedGroup 6 0x9d40f18d5705c60a6c16f83c700f602e430986f90c8a17f409e8d828bfb01ec05c86130df21a141b080ab05fa0d3c212923a84eb078c6ab82df05ca0f1c062836105ae01ec6fa821b042e06ac10e90d51a9e093c6c18d470076080c03685f90bfa1c2437c86810cba464413a84f92341353e16b8d711b6a353c17e803b03fe01b42fc87090d020d3c87dc43119a94356062836103c60b7c1728df5042e08741e380b90c261be4342864521aa461c86484f9040246446c150d583c60b8c14d80c51ae2353c0ff91429beb364c6b6824f040202e46fa917d0c1d355e1e482d7015617146ab8d8b1b7a2436100890c9aaf0f1c062836105ae01ec87d90d5043606ac2178d771b56355c127820100763462217c36105ae02ac03d85c5217a451c05c82fd0c2231e4916870b09f210bc213868f0a8a0e0c268853109521b645cc87110a421bec2da8c0aa1f70f1c06080c506c20b5c03d92070172183c63c870909f21a642a2854f07ba44241c98d771bce36ac1cb83950402431c63d90fb1bc1435616b807b1b26365c12880b9245a10c466942d783c6197c16b4d95817248dc30842d785ae36548f581e30b8a12ec70f4d95a46647ac16bcd9505ae17c2092c34f00220bf40928ce485af365416b90d5079237642be857307921124055923b8b8a2c3c2548af6a44f10c408f520b831237926cacd951c16482c0c4818719b9482e16b91e11b2a445e166807b0172184438586310c1e1c242fc83612415365616b91e1015601ec1e492151b2a37946ce82550172184438586310ca2051c0a4800f222d48560c4818b1bdd442605585c5221248b26cac3c707920b5c8f0807b1b2a485405c92199a56095469052159b2a0d846958d3f198e10c49164d9585ae478403d8d95017213146f782551b49365616b80630c261be43138c7909f207ec14d84c523a233b263cc6130df21a14308870b0c62464410992271bcd0b5e0f182d70cbf0edc1dd922504c90b5e63c865f03c648946ca84c505ad36560f182df05d6349a63ccc790be2197a63cc65f079244a40f182df05d6373432f81e305be0bac6ba83c90cbe078c16f82eb1bb2197c1e381e305be0bac03d921504a648a46e882fd2322078c16f82eb015601ec341870b0d1e0dfc1cb8d9523de31e290ac1e305c60a6c05c86130df21a1432292150426004c0f8521589f21514909c4c52429197e90c865f03c6171490984baa46f1c2c3475219a4320edc1dd9236a433197c91d9218a47b021406652198b8a48621c6c087071948ee32f83c90c1648ec1b09196a47701ec0c4922b8172184438586310c1e1c242fc920b8156482a32fc65f245648de8f58e0aa417482c0a44df58172183c38485f900da00143234c81810a085c338c27b0199197e9158de5245602ac7058189076e031403d83c71c0235fc12b80b90c1e1844384870b0c0a18c4328868f0cbe0dfc00386711b3a47bc10b8c81043a024232fc2570182031403d8393072a0e5c6fa8c8123de015c6ce865f015148ae9159236a47335b48f78c6ea46f47ac91ace1f246713146a1522ba45637bc6bb818b1be20eec055807b078e379c17e923124524642918c6830d0a1c2c37c868f0c260dfc05c839704a648be63d91ef1b2d48ae1dd807b031248ac30580b9194e184c37c86850c1e1c242fc83610776487a916c6110c261c2c37c86310d0a489c1a7522b83120eec03d922b0172095c1e7522b87761844309870b0df218c43429227042648a627c9102a44f0624055807b00220522912c5c50975488e05c9133023d48861278d7e83df078c16f82e30a921534172829b0a9e13e46d88d7f040207ba90fc06b000e0d3a90ec0e72421486e2e28215810e0e42055c2150b8a02ac90cc1e30975085610a80ab24270f246f8421581ba0852908c0630199480e6d491ef191d43fe8c78e0a842b171405581e321fe08541dd8e010772085610a85c50156078c8cb84baa3f313e432382011b61465e1e48e0aa22f0b241074215815608548cb86db9c2613f61e4918e842b47e488b825500f6062405c86130df21914308870b0ca202ac25191971b0636d40d38201042a4524268852f09fa1b6c38687130ba62462900c3c9097547e605591971396384a8cbd11704aa01ec0c480b90c261be434286110e16194431880ab0ce2465a88bc0ab222e17140f190fea32f17141b09197069d45360e582bf04d9445e0558dfd1c260ee46d48085222e363c165860b031201ec05c860f0e1217e48fc8dc10402382c1b0808500da00dc01d8c8f229a35aa8fcc60f0e1217e46d48085222e363c8f291e69bfb0f248c789cb217a45546fe51f7840246ce14f90d6a2ab0eec1dc8e00a17b094412b8d709bfb272c1e4818900f602e430986f90d0a19146fe92091afe36746d88085043608040cf81ea9bfb17140f183c9097e10948a382fd06c20d3a4e5c3c923d5050664d8350815702ac0a08e1e85af078c8aa82de828302ac0a08dfd1be2062c03d80dd04aa272c05c86150dca19cc0318e0b094e0b5c14d90bd09f207ea85ec0b90c261be43429210a0ef03041424dfd815637c40558141031601ec06e8d8f04aa15cc2bd850d139602e430a86e50ce6129c6fe5063a3f20e426fecb1d05ae079c48c4141815605046f8c5f11be1050605580dd028237e68f08da8828302ac165860b217a)) (q (ReplayFast.packedGroup 6 0x55c076827519e2329c6c7829f22da03646a1414184b605040f182d70bd717242e285ea8ec7334c8db8d2082830edc06480c504b6078c2e280dd0282465c13a8ccb23c244f43b18157005a03b46ce8ce300fa366605c85e583ea184c14d85e4999705048cb827504b6182c06e83b7018a078c2e2876302ae00b4076821b1b3a35fc671807d053e17a234cc3b70d3210ba651c65f1b1d10be1db80c5085e35b4669807f053e02e489991788ec702ac68541418192031412d81e30b8a0b5c0ab802d01f2086c89e890d03ee13e40a083c518f20d8406e83b7018a05242178cb700fa00e43b1414184b60b5c48680c90b8a03140f18157005a07dc27c821b227a0d8406e83b704ea36a403e80b90c1e184c38486f90bf21a140a0490d818a17140f18157005a086c076890d18f30634678490da27a03741db8da90d3301f405c86130df2189c6c78cf10cbf0a7c08e42d78156345212dc0ab03c617242e280dd04b6341404190f102ae008407c837d0156337468290bb076e0f1c1e48de71bde379417e869884b747ac12d80ab079209d41db80c9018a03740f185c505ae342c03e825502ae02e467180ed0c261be4313811d19460a7c6bf425b87920f1c12d85c50ae615f432f8e0f19ca11242188af68cbf197c8f083c904ea0edc06480c501ba078c2e2890d02ae00b407681f709f246440a4868704aa1b946d28cd30c52489a486c65f23c202ac1e48275076e037467e82551219197e05583c904ea0f1c1db80c501ba078c2e28c791b0610bc6868e0f04ae01f432f4c79879209d41db80c503c6171463c8157005a086c66582551a8f095c6b64ccb81ba243263cc0ab079209d41db80dd19f6095c486d2290291096e06e80ab03c617242e2825b1a0a020c8788157004203e41be80ab19ba341485d8211076e0f1c1e48de71bde24346f245eb810643c40ab802101f20df663c80cc84b703748f583c904ea0f1c1db80c9018a17ac12a807d0172184c37c862706fa096c651c0ab03c61714685815719c600b407690e10239096e05581e30b8a096c6868e0f02ae3394076922686fb17ac03e8255079209d41db80b90c221c2c2ef83c7018a2e5c03e80ab0422078c2e28d0b1afe38040ab81a706fa03b407c8015007232ca5cbc0ab079209d41e383b7018a078c2e2825b1a1a383c6c1865f82ae33940768617853e185a2f5c0ab03c617242e280dd0bd6478467e865f010643c40ab80f9172e484463cc0e702f52e5e0558cfd19a6171404181e302ae03e4651803904220f1c1e4842f1b4a0b5c486c37d0d330d84218868f80d60d3c303d0fd0bf117ae8f580dd018a0f1c1e485eb05ae10bc13a8257076e096a16bc0ab03c6171468582d71b3917ae05581e30b8a33ec16b8d6c885f02ac0f185c51a1a367c16bd14502ad096e055821106f2096a13ac18d032233b212dc07f06c2052405c84f90c1e1514384854f1995052603f85eb232102ae06e80aa827b0ba455a41258c0e096a07bd1f322a903d6100827481570b5c07a83b7077643fc6d883bb015617144868d7e81eb03d40928e0a81eb04940f180f505c603dc1538dcc81ef0b5c6d880f7244207ba07bc1e305c60a6c03d83c91afe381c100824f031643b405c91311b3903d609282d7015601ec09e80f523c2463c64983c9242a367405c86110e1618c43288149001e439207ac125241604946f28125027a0b5c055807b0b8a094405c86110e1618c45848b0f0292003c07b80f5085e2c1c268859909fe17f637986d2885f47e46bf413d85ae36c2092c13d0be204940f185c5085e04f42fe91e1222d17f616b813d00f6182c2fe8d57017117f61b0860f0e1217e46e085fd1b1d04f609283610156171409e82cb0a92153428b8515173241545cb413d824a463c0f185c5027a10be25d9214827b0d84217813c8bfb0804038442f80f60b5c903922a827b0b5c09e842f217a093c6bb442f827a04941b0807b017210bc8f9920918f110be03d80b90c221c2c318860f0e1217e40558d471ad904f616b8dab1b2647cc6fe842f1b7904960928d5705ae04f48f081250be2171c2ad8dc1059a0d8403d80b90c1e1844384870b0bf218c43288da9015601ec2e281491616000c007806d04c6083a092c3c922520f1c1e4813d23c20d8416b80ab03c617142b9857d0d1e0b8c14d82a708921a64092824d1a9e2bda092c36100f602e430986f90d0a189c0928dd90bfa452a6a7d0fb1b791a666d28d9f19a60bf486684310c5a1a2c1a7468f878e0f2409e80c1019203141b082d7015601ec34792070172183c3088c790e121c2c27c86990c6215148d1854f07ba0e4c6a78e0f072e322c0a38159014d353e30986f90d0a0d8405585c5098244246f58de705fa0e541a78d4f1bc11a3e1e383c9027a47841b082d7015601ec2e28d971b4a364c6cf825105fa02e4308922d0e16109c3478da306fe0e546cc8d4f89520dac5cc413d827a353c6abc1891be1353e16b813d0c820d846e08d8f00f602e4308870b0c62183c38485f90156351e100806d00060522320c1df0c1504f61b082d703c60f2409e80b3031648546c58dbd05be0b8c10082e5053609d43208da484eb031410d8217033e0874887413d87920b5c03d81e31aae0b8c14d813d1b1636f4100824f017244c486a413d85ae09d4105813d0d0344fc1298d70827b) (q (ReplayFast.packedGroup 6 0x82c2e285e501e6185c23d812500ee1884223836f053e05e464f8d7b247205841cc88aa8c43171455084a91525185e7038d67191617ae17e8041072e035c04880150c6618222f2c5c70b920ec42e28c6b18be0e5c56d43918156312c0558c2f1856306412b8041072e035c1aad1570121078e0f182751aae345213ac3551a0a272c13a435593964852106c47b18d60a7c6c541e383c637c40f18e1303c615fc2b982b3246a083491242d790e20b3c43d420d8b8a083416b8a68841b07bc10682d79b1e0a7c678420d818203242e485c714de0de453183b10756012c83241ef8156315a0f1c57f0ae60acc0f18d0519f6330c14f85730afa272c68584491a2610c453341e38afe15cc159813f224a17142be91eb13960edc22481ef1bce35dc6f28def19ba0bf4218847b152624fc0f3835503c648c20f7c9cb23d615f42b98449076e0844635820d01e6360c7008e0f03de185a108c5c514d248ec6c5829f19d908361db847b18d6362c69f80f3053e03842f441ef81c234da0f1c0e11a55050605580e1184d04fe09f825504a635da09fcd471b2d03d69078da4815704fc05581e305c60a9c16f82f501ea04fc0f182e305360b7c17285eb041a0f242f840f58156050489584fd05ad02ae09f81e30b8a07bc04380ab02ae00bc1c883c505be0b8c172829b041902ae0f780870c46050405780b3027e02ac0f185c519f633fc1088cfd05be0b8c10d82e5053600c407a83908423188c0558cff19f607bc09f85f1028202bc059813f03c60f1c16f82e30a920b9414d854f1a9507be0f7813f042217c212dc6e50c41084609f81e30b8a0b7c17182e505364804106c5c50106078c0ab80ed21e205640a0820d236e063c69f420d998e061467641ef8c46050405780b3027e02ac0f18cfb19fe08040f7808521b6086c10e82df05c6067c86e41ef840202ac6868141015e02cc09f81e305ae33f416f82e305ca0a6c6a590cb0a9e19242a286bf09f21a248c88d0a828304fc0a080dd03de24342f841ef8282021c0f185c503de055c0178391076e0f1c32087c283df0504311813f015633ec67f824f04b617c20a0c0dd027e05040f182e3054e47840f7820d03c604fc17180652381083609f81e305be02ac10882d719fa09341068cff0bca15244e482790ea5179667a83c9098a344a0f7c13f0282078c17182a705be07bc17a85c50106078c0ab80ed005a43c40ac813f05c60a6c16f82e523c2018c2f5876301820edc03e90f50172179466341ef827e05040f182e3054e02ac6814141827e15fc2b981ef0d0223fc8e6814123351a0606c80ab19e907be09f81e30b8a15fc2b981ef05be0b8c172829b0d32020c8788157055e056401680ed05d6086c34087628d3304fc0f182df015633ec12791a519fd07be0f185c50d32020c0ab802d043604fc2f88929076e171434c808303c6055c07690f102b204fc311854d05be0b8c172829b0ec607bc1df8d5d19c924a634c87c38b8a020c0f1815701da00b48788159027e0b7c171821b05ca0a6c3b1807d0172183c30987090df218d4313819d023a331a34cc623015633fc6868cfb077208040558d0d00fe04fc0f180b921da184c67e86f90c8a457c1714623827e078c2bf857305be0b8c0a0c2eb055d04fe05581e30b8a04fc682808302ae00bc0a08de707220f1c6f84141815604fc66e8d050b8a020c0f1815701da0084016814111fe01fc3118d7723c21a146f886991b32063c27e8dee8d330efc6f24623827e337431181811a55188e0a0813f1b5602ac66e8d050b8a020c0f1815701f232b447f91630bf21c24311860f049e01fc07680b9023e0edc1e08425097e37ba09fc141027e1a648f08685121a24a43e18e0a97f712945fd47c38b8a021c0f182d702ae23fc01780f907220edc6d487c3198124361e3918e8d3324a40a0813f217a096c2e2808703c61a640ab802f121a0e4234cd0bd05ae096e05581e3078e47cc90d802f060243046848cff1a1633ec892803d06ba036c100806d0bf21c2430783bb017104fe09f8e0b027e050412d91e111fe370463c82d70b8a020c0f1815701f244f486786991b3e32dc3e1c07d00721f0a34cd13d00fe02e430787090c6a078c87881591a8610be174819c84b724a40a0813f0c160b5c2e2808303c6055c076802d11fe096c25d813f0c160b5c21790cf194d10be03f8e1284b7086c34c413f84b6463c0a0813f11fe42f46d88d7f125247dc671413f84b6463c12d813f028215fc2b982b3085d24a60c68183198d23fe06c80db1a4510be2e2808303c6055c010854d019a13e406784bb217a15cc2be8275089205246da8d8319ca383c1008431053e23fa0a4c3bf029104fe12d80ab1a1a463c0a080ab19fe02ac67d820105fa02ac10885c50a9a152428b8361027e0de4494425b8282078c2e280c501920edc1e480dd04ea096c0ab802d01da03e410d8685085e36c47008ce3196601fc05c860f0c261c2437c85f90c4e458c08e90e11afd10be0a080c50b8a078c12d8157005a03242178b978a1607da342d2071926364a217c141217a0f2413a80dd018a17140f1825b02ae00b410d80ed085e01f42bf857305662e5c179812484b702ac1e4827501ba0edc67f8d0d1a26342c128807f06c20bf405c86130df21a141a784311985050612d81411be1329e2e2808303c6) (ReplayFast.packedGroup 6 0x184c37c86270c8a0474076800f218207c406592088127020c0558c2f1896309c610825703060a7c62b807f015605041dc80b90c261be4322922903e2067c0d3821b1865022e04580931a1a345468583bf0bca47848928d0519ea060c67e825519fe037c05c86130df2189c17480630afe15cc30881a90bde0ab40fa461199fe478467e912519f2087c28591868bdf02ac6118063035207d4093829b23311796049808b01ee345227ec1a905ab018c5cb427580620d1a07bc50b2205024e049808b1be234ac8c783c92201024e04982f3011603dc6da8d3705d21b6c32942658352076a09ec1a903b103de045809305e604f413282d501ee09d42e283cf817e030425d427585e603dc03185c50ae615f403b82750b8a11ac25a40f7a46636f469f82e901ed0b562e485c50b8e013402585ef00a2462c1d9888511160de443f42658116024c179813d23c2018c2e485c7231e031406083c90c62012c285807703ee0dbc0d483ab0c8104f609e84fd03dd024e04982651be1083e2638dea8127099488a808b23c24494049826503de06241668df9079e083c86780b8841f03a403186110c2a1c2c37286510ce60b5413f821d041e067c0d181f70d02013c6b542d581d2062403182e504f20b548d4829b0d0200740fa43cf81d217142b9857d050a0bc40968275888a12d2132c9cb012503d607080d718cd024e8ca85e5246a022c30b80e923e2478413281e305e203d4049426584aa483490c41e3877e099207ac5730afa038469f847b247604b421f4093a42a478489280b90aae1844385865105e203a48f0912500c60a0c10e82b503ea067c10780f48117022c68681e31a0a42f467f82f319ea024c68a8d0519f60ee403f827501be060c05c86150dca19cc30787090cb20ba48ff912f043a0f3c86d8cfc879f02ac611806104460b5455e8c6303ce039434c8ab884eb0f242a785488127022c68984c519e9022e04581e31bce37c40499194841b0184027807681270f246d58d2b01be05fc6bb824f015630fc030807b0c46183c3848605244a02fc2a685490d321a0463d8035009e05741cb8093041a45d207bc5c5156a11ec70f408b811603dc70942178c6a067207bc1e3011603dc6e0820d1a8642f46c782e9031201ec0428217043a08dc4e881fd1ad5083604285c7220a085a07bc1e3011642f40c4807b1b8207bc07b8da904ea18443858651041a069c6c7420d81ca012c04085c90b8e083c10e80a920ce0eaa07bc1e301160bcc6e085c90b8e091c0bb80f70ec6078c04582f31b8217240bb80f7034e42f40c4807b041a1c2c3088622841b01ec328820f0446323a07bcd2118e20ba40ae887a8117022c042821b0356085c10e81e3217a062403d820d1b0636d46b08d3703fa0ba406f80f7219108360f1808b010a086c0d5819f0046007410680bf019615342a483cf0d0202ac6178c2722ce45dc1748796879f008c00e80ab0d0230da106c5c7010a085c10d81ab0496067c011821d217a062403d80ab01ee08341e480cd01ca192461b420d8c420f3c03d8189217a188c30986f90c8a0bcc2bf85730566049423d820d1ace07f40f44649815630bc613916722ee0ba486446218cc2348a045c1e3011618840558c4b019615242a680bf018e0bcc69b86990c91188604580cb0a92153405f80c703c615fc2b982f30566188434c80ab185e30dc6138c2105d20a7c52f46218afe15cc31047639a3a333c637469980961a0628b80768117078c0458db50b8a0bcc69b82e92402194e2e28ab51582129c70746499b3e36d42e392168c83091405446338c2a02e2318c5c90b8e091c0bb86310c66190423d8d3f199e322a320c5c5156a2604174822318cd18ce2e28d2318ea36f40ae847b110918c62e28d9318e234846d2815d05d211ec44c413d8156171461b8c27097204f2045c08b03c635c42e282f31a3a0ba455a847b2402362a13ac3b922d5022e0f18275217a1714045920101ca062403d80f5034e188c308870b0c621944107821d224e05640a3814301e631aa311c3b90172038c88f408b83c60bcc2e485c50b8e0ec40bb92010115188615986208117171c12385c50c4611ec4428adb156a2604045819b18cd09d62e292010c2d078e0f182751a2a096432946218b92171c1d881770bd618cc14f8d1d0c4231ba319ccc70c42317a311cc8b1a7e18860ae839710fd185e05591888bd717145378a6906f2298a13ac1e3019647ac6f881e3019647ac13a8e128bcb34dc2628e0e84eb078c06591eb0c1615cc0be857f056615cc2bd850d219e01ec05585c90b8a171c62b8d8f19e2382c6a1829f01e603845378a6914da45b41bc834b14c629841b783aa83c7078c13a8d1483c709d40f18e13010a085c10e821b033e082c03d8cf12406479c70580f30bd50e466c384c71a3909d60f191ef0b9215fc2b985c70afa0ec41c883c904ea344c6858d051a1a33ec63183970566330c224829f08622a0a13ac1e307220f242e385c923de0ec410585c50ae615f413a8de7245e37bc6f2839708f63374224843117590e46042821b004632042a4427580f609d40f18085042e08748f791dd139645541c885e51b0633947008c851c1e095c14f80f30862035c8b645e58afa272c2b984490afe0acc8f580c100f6171c2e491ef0762021410d819f0046007410b821d23ba))))) (q (q (q (ReplayFast.packedGroup 6 0x18c0fd4219810a086220ec58d0839123e2e2848e8923171424844938b8a124a246c5c50919029e04080a6814b020405244f78b1613da211c58d0845107e2c6841e8837163420d44218b1a108203bc06100ed170e2c485c28c6b020c8274151810605420a7c083029d0556041815481270dd4049421b810a086a317c04f20d118a60558c528c4f02ac62746238156312a30bc0ab188d18560558c428c2702ac61b460f815630ca305c0ab185d17be0558c2a8bd702ac61345e581563082296c0ab1839111e0558c22872318e40ce437b80f603c40ad8142859b036c8b142118a7a17420f1c5410489077e12880df05d209b20abc5410755054e0c4829f23a104fe25d84bd07e2124a049c08b012617c4045894b05c5024e2bf857301260aba092c6750d2502e6384862e8127022c17582df019647ac0ef408b8172374404980b901ea15fc2b982ad027e3714296808b23c21a12045c08b012602e407a813f0bd6018409d857f0ae60ab40a982ef010617242e285c7024a0dec29691e102ae43040aa80bf032a07d40d48245015205ec09483910bca349a0abc061005a07d209fc08b0bd6018405c85c90b8e055c05f807703c6273409f813283c717242e383b082af022c2f580610172020c2e485c50b8e43c40ab80f902f604cc0728077027f0db41d540b9815604fc049808b015602e46258db51a6e049c06f82e9025a38340f181950599078e7068ce5196e03bc69b918321e205640ce86390df2189c08f84250852469c70740b9812608448f0868505e6022c05c8127025a0e440c68447032a078c2f28c971a7634fc07784290c1517960c685ef01be0ba403f80830b8a17940aa815921e517be6dc84c31b791796031802d01da07d414d85e50239111e045809323c21a141c8818d010617140ab80ed0772111c2f7860b8bca047a2f7cd3b084a10a48d38d3e888f022c878815901260bcc8f0868501720e440c6807f088e037c17490f2888f022c2e490f102f603942e2808302ae03b4016807f0126478434284471b81179631486e50c2a17ba223c063019a07d46d883c90536353c070916c872301fc04991e10d0a022c22383bf19c502e603f80ab186e459c6108c27031a0ba41c88c1d01de17940ca8c53078202e430986f90c4e047408f829b094a04922f2c0ab184201fc2e290f102b2067431c863b0df21b943138615023e02e421283b7078212fc6294391815630cc61b85c7139a3064123822312ed0846055813f015608446258d37025a0e42108c08b012615fc2b982b305e6049409d815306f60844093812d217a01fc223818d0bde184c37c86270c16065430781590bca03bc65d84c11979183e0c680830b8a05548bf80ed053e047c6c384291b15182e04185c521e2055c0ac80ed0bc917be03f86228bcb063430786130e121be431a8627023a0a7c6b88d1d22de10ba223ccc719aa060c06f82e90172183c3848635033a33a4261815919da06548784211824a04ec0a9837b00fe42f404180ab0b8a30bc61b91671842309c14f818d05d202e430786130e121be431a8627041e307407c914102a9083e077811c827f30fc0968deb098e34aa049c09300c6022c2bf8573027e0ab40fa802d2182065488c8d26827f022c0498063041e07d401690c1032a04fc05f812d02fa020c2e28155042234dc70682cd8986383a108c15923c203dc1668211050a0b946a183b900fe0384879420f827e03a415a8285025a17142b9857d041e111425a8211a426387a107c0f7012504fe04980ab01ee315a07ac0ab1875024e0498d2b1b8a02ac61f812d041d024e045857f0ae60acc04985eb027e182c07480610276054c04185c90b8a01dc1ab80f523de086c016815502f6111c09382850a9e08446e840f5811615fc2b982b3012604fc30580f50bca15ec2bf81bb00c203a42f58077010615ec2be837106de04cc18580f9006517ae02685ea8bcb024c07485c90b8e013c83383ab0bca37422f5c0830b92171435b45e599e217942f540f58126049c07480610bde03d402580770c2e0af429082848c2f03a4030804b00ee020c2e485c70576185c13c836f075602a207ac5c902f603d48784617809603a403080770ad615ec2b985c706de143427b85228bdf024c0279069024e03a48da80f504760a0c28e81d681eb05f404185c90b8a03d40bd815501da384c03f8cf1077202e430986f90c4e328a2f2c29f1b1d04fe045857f0ae60acc04980830b9217142e3813f23de086c1d8802d02aa05ec0938dd10a5b336429685ea842301fc30b413f811615fc2b982b3012603a409f85ef04220bc48f8452d853e35d2108c09301d247c4049812d042234dc1c8c4c71c19084604980e90bca04ec0a9852d04220e44310c55705050e460748061009601dc15d812d0276054c13c85490a8a032c878836f0a26028c310839106f2190414f83951af519062e28a9f12022a844ed864115390e46322829f072119164ec88fd151a2a1c54786418b2218c60e3905c8c43331c2638ce884231724049812d024e03a42f2807d00c204ec0a980830b8a15cc2e3857d049203d40bd828321e205548f1854f032a006c221807706ae08441bd83790c2117be2f7808a8c2f03d4092837b06f233640c68611817234cc30745ef929646d22f2cd9f1ada34848c08cd300fe0a7c1dc80e10172) (ReplayFast.packedGroup 6 0x34cc67d82c7058a0bbc4488cf9131933ee4fc82ef9a660aec20c85a905de0b1c1628cfb10820bc417180bf032605d40b9812f093e012c0544cfb85de0b1c69982bb0b4a106467d85a90b4e33e444184a905ea21c413c882d03f6079c7f2854b9fce0f242a542ef9a660aec2d3858f13d612a46938d2b10ae0b244ab8d4305de34fc69086e69a87215c16489570596467c38b85f305ea34fe12c82790aa227d2695c2f10596467c38991ab236234aa693c4191a660aec2d485690ae6174469389570592215c1788d3ba33605d2699c5a90b4e15a42b98d1d1a660b0416182bf12ae215c4f589d5059e467c38991ab2362349c2e88d2b893a127c24c89e913ce34ac4f64d339a3a278c1628977058e21ec2d38ab30b1e15a42b984a90ba61c4c8d591b11a66174429d8541157a34de1eb8aae9a67127424f849915622abc55a8d2b87c211342028395209110662d3858f020a106468e8d33058e0afc43d8ab3022a2ac468484a91a5534ce20c8d1d020a16a42d3858f13d627544f182cf0586175442b8713022a46ac68489e89a571a84690d0510ba5347656082bf13f1344e4fc8cf1858a263220cc41905760bc42d482f505c602fc12c82cb022a044c67881050b4e163c2de813700ee148428f8d1d16062bd44fc8919162e071c6894d1d9a422bfc68e8af088330aec08285a70ad215cc20c82c7058a220c44888410952347444084731a5621f422983d9111a14ec2e8849520da40aa695c5772162148443f83d71119106615d81050b4e27e44f588570592255c20c8d1d13d110662b4857308e610642e88d278a7615044fa8d2387ae279a20cc5a713d627e425484950936106483689e71a4627bc1eb89f50a4227942298317207d348e4f3851b07ae27d2690c6ed0ba9347667f82cb05e1344e67f8d09162e1a9c688c6731a1713342724d0987c211342034d058cb21b1a681c4cd22b933fe1f0844d233e101c67ac6a50e2933c62d289f1058e0afc4448ab9057633c42d285a715f62c74082858f022a0bc457682cb07c2101c350905119ea175a678c5a519e133ee2d489f1058e0b1415f8889130a2ae467cc2bb05e20bd413b82e3032605cc099812f013a11d403b4cf58b4e2bec2548b1c99e333c458d845b08aa2bb457d909719d933c622585a715f611345768cf1022a33b2678c577083a1274676c9f119d30b1c4444ce581f2053a671c5730ba133761f590b099b30fac20d4cd589c61a7c36e43498b8a174219fc33f003e0d22669c57b0ba1333e02b83a106020d02665c4a70991331e24a83eb0839330e8d586c909c615842024cc187c246ac2024cbd8b16174265dc3eb084132de2d7844899670cc4656c3e9083d329e25185d299470cdc27b4c9f8b5e0ab264bc7050b71324e37e85b8991f04642104c8b89b613640194c8588b6101418683b4990315a42e84c7b822a107263cc27905e531d6095817498e309e42ad4c6780fe01f46334c6f8dfe1b72635c6b90dfe16e2633c4cf0a69318e1f1848098bf006c0ea4c57893e4214066808102ed314e24b84928bfb17f42804c4f80ae029a625c05903b5311e8b0868298870d4461fc60700d930ee01f80d3185e30de1078c33a2421812617c163011930ae2c581da984f00f41ae83510c0e01aa611c04b014d308625883f1091930762a083b2983303042a44bad81d22e5e02890668cbf063432f4aa189e60d0c1a3836b092a107254fc0d700860e640484a93809e2a361b88076950f00ec03649db877a0eec82049d18936272e2c685d0939302040bc49c7893a17420a9c29f21c6054a182c3050681252e0d091e5136607a249fc2c5021124a601b8365073201ac480d1d3011d23fe1cc83dc91fb0bac16d48ab86e204ca445c283015214e482f47c3832e41aa3cbc46307d242c23b1c2f9069d1c4630f86088e1b153c292470b8732023a384c49b08391c0601881da8df306bc0ed46f780620d0a37ac5890ba11bc608f91fb0289179e12d85e68ddf008c0ea46e5853645b236fc49b0ba11b6e17c83508db313cc1a246d1811a1b443044305860a0c0c2c346d780d21b564dc86408da345c403446cd893a05da365c0d5008208ac36542b187c60c5420242ab855615e415846cb80f244ea1aac07906a91b160c0911c8d8701e48eb420f8302083a340c0610d011afe0c0811e8d7b060490242138776084a35bc079138d12e605584b88d6701640ea414380f6050a048c0790121051603d8144811b01e4046438180fe0e020a3c07b028d0dfe03f837e811f01e4047438380fe0e0a358c7010de91abe38086d48d531c04357466f8e0219ba34fc7010d951a5638686948bc71be42f1461f8df2187a346c7091a21176e38485da8cef1c24346466b8cee19aa32bc6770cad1a6636286c28d2f1b1435e46938d8a1ac2342c6c50d5119fe36286968cf71bbc36f46758dde1b5a339c6ef0d9917b638885ec8cc31c4436c46598e221b42329c6750d3d194633a867e8c7f1afc31f46498dca1aca31dc6e50c75177e38585de8c8b1c2c33d463d8e1618f22b3c6f70acd17b63788566802b17b400a45e78bce00522f1c5e30029177e2ef80148bb7176c00a464181e6444a1bdc17f06f506d62d381b48713021c1c440ad810202b2054c081015107d603181f48717021c1c5438f810e0e3a0fcc06303f107de03181f683f7)) (q (ReplayFast.packedGroup 6 0x138a3f0c3e121511e7e3cf880e8fbb09e417a479f88c2112c1f090a91f4e2072386c4610f2a11d408283d90fce1fac23687e91a121a9c339870d0e961e7c27284cf0fdd1e7e0e3876e8f3b207c408879b87c242a48458d088f331e640f3873c8f2b018409747758eea1e1e1b083651e451dd603087659c5a0d64715474b8a2a1d2a3a4c36106ca4062324c6490e991d1e623808e8e77009400b84f106891cd60308e9306c2410a230c4610e761cd4220473b88c21d1c39ac73b05760ae43a487348e9b147c28d874b8e7a0f643a6474980c6005c01187490e960d847f5864903fe076c7e5474b817a018c0308017004639a432481db1cba07f473982850a2a1e723a4c0bd00c6018400b80230e96076c3a48e691cba07f473982850aae44223a5c0bd00c6192428f851b0fe21f6414282691fb11d2605e8063002e008c0ed87491f62080c7ec82850a421dbc0e387ea8e9302f40ff82011f721e54142474788c2018c030801700463a4c7ab8fef20860d843a381ff20563f3c15c864903b51d1e03087470e7a10b41b985210a3e1464186874d0e921d2c1eb84cd0e7e138c19586cf1bd61d0a230c06108c21d942208747089a114c3a1873d06e61484195874d07ae1cfa3b2c73b05761cd2230c06308c242946d282bb0e763f942e190271e921694215879a88c311842d482b90b85118623087750a321d923bac4610b1202f40308025002e008c32481db21c60d7c1b483630c2e3a1472d8345068607f424d8e71050a15642e846498a22146c88983d90f3e079c40f446188c219243ba851f0a42005c01181db0f0d1f6e14491028f0f02f41428063098e1e1c1018f708f0f018c7bd47758fb6438a3b6c2f9184d19263ed806300c2005c01186490a42146c3b781db0fd6071c72a4649817a018c03082851cc2192428f87d904d21f8a324c06100c602f41428e61002e008c0ed8e550c9209a43c381c7103519263b681c70fc111862d980bd00c6018400b80231e5a147c29081db050a43c42df8faf08c238cc730842b0eea1f74134881088c33ebc1dd87db00c6037479c8f330856118432490d49e73018c101803b1e7201ac21585ff0c9211827d7c06300c2399c7d782031fad3cb63ed80630fce131c8728f2d1efd43962d391009e5b018c3f4842b1e591f6e031806106be0da47334775a2021f6c15f87748fc711643f847958a2a148487247658eca1e5415f87e28f2b079c15f8794a227144428f90e48f3b1d940e3879d03ce20623b2c76503ce1e0a887c1fd03fe39ca884c0611d29362e06480c7097a362c25d510585960aca881c4cd1a16168486f510187d2111287fc645063943ee0308e931c7210ac748479b901e1e6c0f387469b170fc4222473b8192031c6c584bc8e6b1cec15f8734a1eb12642e850f39cae07f473650f180c601847318fd504063eb2876c20103fe3ed2872c79903ce1fb2871c7d9057e1dba870c0611cf208047ff50dd802e008c0ed46df8a721b7a86ac5ff0d0e0d8490f50cf849e191a2eec5dd03d5433624c817a86b70be41ad834e9177115445d50cb8182153285ec3010711121e24390bea17706cc0fa50b18612161a0f8c25303e1308624b838518411bc60c380f302b61bc2842c0e500ed41b615f89f48d7719ec35d506b856a0bc2834c0610261419e03181f700520332832c6fd0d92138a827c5af0b0d411623790b0a083158c14c4fa786323e9626784e29df716bc1f884489df30c5c2714719894e1c642b0855f1daf14bc86985d29d8f15142f84719894e1c647074e1f8b9e05dc0ba80530151384e2d7843e99ab133c66a852e9c1f129c23e4e0d89a214ba705c5410146091a703c2590aa1380634f86ea9bfb041414c4de588e6170a3a9cde50ea51ee66da87b89bf31aac21b466b8cd6030c3c6c2e305e11cc63c681070e6137d61158ed69bdf071427545678ace37ae34284049b531a142b34d938a6e17426bfc37920911f4624f83b0888711ac22147939e063bec0ae8ea48ed73be40fe8ef48e4f020400c80850052076c12447078102021413c8da88cd70aec3e887931bca1d4c3358d7f0e4d19ae6c981bd1b1e04143b58289053219ac3838de09bcf173c12346cd8102020c3664de5858a1daa6f0c5970b6d37462d584449b9b3c040ae8e9c9b8b021c04083b09b8307146dec4cf09c936e61bc847c9b6b021c041849507d6124a6c9c081010a020c6c982489b63006401481d48a0b14142c34dab985609226d4c53b048d369615d8d8a9b4709246cfc0190052076a6cec62f05e93666043808307e2124a6cbc03700d6474c35b4d938b9e05da6c7c081010605ca6c5c5a70b85361e05d82829b07169c23685c29aff0b1c3b54d7b82c23b1a6bbc1b103ed06e602b80a8836f06dc0dc85869ae301f412691ae9adb06842ed4d6b80fe0f043464d6784ae06448a841cb83fe06840e54d619ac213042638f9c9ac340fc2628f9a9abb357482284c51f49357626084c71f4d355e0c9814e9a9f16642ea499193221bea6a5c4cf20b9351e82d85b698df31bc2984d438aa217cc3814c3f87760d8461f83529a7f11ec1bf4d3381de03cc74c4d2b89e6076a693c5ad0b0d02b627b853d0a7e02b2690c0c103ee007403b4cfb830244dc0914cf983260b6a38cc6970e321aec33d852f0aba174a20cc49f014605ea177c4190b52) (q (ReplayFast.packedGroup 6 0xdfc348812522e218341d4808f1d55019e783818100c63c44012801700460794755865f23ca0ea4786806709e6076455084190e45197e0c080631e22031c2fc85ff224218ec32f811d033a3c8414d82e505c10ea60318f11002e008c03491e504023c3478b84f3047607620f2c079006e023c304860522e244d4346806903ca0472152c58d02b20ea4755815d1dfa12243628337054a0ec21d4c0bd002e0ea4053425b801e0d5c23083db07a60114378871f0e3a11dc1fe8365018e02f40108017007203bc3a18fa12076060420684150e223bbc12d815902b6029c7b683a1091a054212dc0631fda00e4085861f04b618e42ff819d23ca0b341728fcd16a24022388c1630e211d0e378800f06ae11841ec83d3008a1c7c38e84770b1a0d941b4875f0192031c25b83eb092a108436283370e850ea61d485d08d8b009400b86c506851cd639a8f5f02c23b1239ac16302b63af238ec36506d20d5c3af80c9018e380c39a9039096e1c7466384970e76174238fc00f0192031c378836902561cd425b835707b20f4c022836520721c7424b8e030ebe118438f8743854a174238fc0c9018e12dc24b875f0d891c760318feb004a005c1a184f31f9607fc39f471ba2420472362c58b0ba214f429b87fa854b14e43a188231036133c83285ba801f10943788365008a0f341e983db06ae018c012801700461b1438d800f068a1dd47a78fe901de3e6435f862520e645842ff91e5059a3f1c80282a503b11c6e03084670261003e38d8357004a005c00783408e3710941b28063002e008c3ba8f4f1fd203bc7cc86bf0c4a41cc8b085ff23ca0b347e3900503aa0a9610e823b0d6e3ba2007c3570a7a162c212875f08c202f403184ed09e641a40078f3d1fda3dfc788843d087600e407785870d7e189483991610bfe01a47d782a5056a09fc10e86b71daa0e9c2e842a58042008c14a400f89e613b42c580210046003c7988f551e6e10f421d81ff23ca161c2fc871b1e9a0a9414a471b8306095c38d868c801f162c27084250f3e1c7410e800f23ca3f347bb8f0d087a10ec07782cd0b0e1afc7db862522c21adc3f38ecf1f8a333c38f807f1f911f9e15282eb0579003e2fc85fb224218f408f81230012000c00780ef0d1a3c340f281cc8e3b02f43f385f923ca3ddc78682cd1f6e09fc15a82eb0e3a3f123f3c0232242047c00480ef0d1a094c10c8f128f3f008401180b303023ddc7d081ff087a10ec4a585870eb30a6c14a47218b22174a362c6f106ca0da402283cd07b60d5c23086c48e3f0a7c12b8cfa8d8b10940128017025640e47cf86c5068a1c7c1a146c59ea6018c7f5802309c213cc7e581ff007647940d085f90bf6448431e86bf039a002410e86c504a608647fa471fa2020cdc2d585268de3011403086f1098e3932378c75f07b20f4c02280611d221bc41e683db0192031c747812b1c5a393438f842509791c7e0308e37030203bc0318e67018e488c12b824f1d0239c417582de8de30184622807f00f61c7c3908e8d1c8214e4244879a8423150405183b4808b0f64230835f06b2011441185bb0dfa1bec8d5905104222014202855f0ba62092108c3d9008a0f4c3fd835708c2126c2c6875f042214aa022c35906c20d7c1e683d308c203240638061008a3a2473b8e8b0de21d6423384b68eb30fac24a812b08411bc6030835906c238d41af8e8906ae11dc09584251c961dd40c080ef023e189491b875908f21bc471f84891d0e1e7617e837e8eb3032406384ba808b0d841e983db06ae1d64022879c8f37031c010905f02a101162308477084a009400b834509e6162c1a0873d0ebe01843cd8e7f1cbe38e40958e531c5e060402280ef023e18948b085d1018e0184010849f092e0e9c0a88e270e9a023a3cdc025002e0d142c583410e7a1d7c06480c70f351e76012801706ae1d641a2858b06821cf41af875f0192031c39a879ba12212ea3acc3570e7a0d7c3af87590e6a16343af80c9018e12ec3cac4950ba11c7614f82570e3a33ea3afc0c9018e01842e284bb0c511d661ab873d082a272a3a6c74d1c4a058471d474d82c6056c711473d804a005c29c84f106851c4604787110215192629c838a88c3118432485c10e7a11cc1ab80bd00c6018401280170eb239e47ef8749068a146c3a6828521c11d661ab80bd00c60184012801706c20d647318e77068a146c3a684f3050a43ca3a5c7491cf1004e009800518851d0e29c88208e7b1924230847521c5192615d846108e61922386c03d00d60c7c32285fa8c931e54082846108ea1cf43f3846d0fd21d0c324870c8e87018c15587f5059633fa324c46108da032406380630c9212f47f2473d8e1a146c2888795020a1184236873d07b2201239ec46108960f643ce470d8f2a041423084750e1a009400b83450896162406480c700c211b439e85150e961fc4402881b10220f4c18c83e10ff6101c30a86a70ce637bc3af85410ba2125c25b8e8b06c240ea39ec46108da1e54082847508961cf43f58819101a1e6c400473d8f2a1184236810508ea1c3422587430fce1fc43f487ed0fba0f84203873d0eaa1a9c0e28d108e871e54230846d020a11d43868025002e0d1403080230f3e200c3fe880506961f743a181d90eb207147e383651cb51e7e230844b0632102c35386a10ce61aac3cf87e3899a) (ReplayFast.packedGroup 6 0x14f434f46978d2e1fdc2a082c50eb51a7e16287568d2f0b1434b85410ff2319c26786dd0d3e12043a046978eba319c26786dd0d3e1ccc240c1c709c908be34b878109021e2411783d70ee508be11785410e9e1e1463384cf0dba08a4370c69f09c91a5e2408789045e14fc3a782630e6d19fe2ca865798d64122240c5cf00f601fc03c85390a6e1e143b9878118ce1b8433f869707360c3418b831b0ee21ddc32b877d090241241ef877b0dc7118c20d46578b9e1e1429b878118ce1b8433f807f00f214e43b9839b062e1dc418d8777061a1b7437f83eb0836112c23784630f161d7c3bd422f80f201f43c887890a7614dc3a787850f02319c3718657045e071439b47918f0a1e4486886e90aa11e463c88e250f151e463c8807f00fa14cc3c247918dba1bfc85b87909c4b01fc7068c670f8214443c04e2388d611026d2c1c51a151936364864c9af700b400d81da9ae3036c0094d6d8b0a0aba4dcc9b900d51776027918c83bf087c0ef401380261772688c3c919f7065c25d41f1834e07c2621c059023510e622883e10871309e16382c912d91cfe39f8d7b1ec130462cf85950b363042611c0e905091b4601b86d0906b13ac243ce010aa104060808486903703946114811908e212c18d8848901f08c427981ab03b11ff61f5848e8fdf137c019479f8b22019a1bfc2fb072a0dfa3cdc1b104311b4606886d08eb3142c0fd474d8e9a1d6441e81c710951d660e181c510c91d364148835039220aa39ec27f0a760a1239dc5d50e2a19bc35782a10ac6140238ec5750ada15ec2c086f1836607da377d14f069d154e2c984cd20ca16da1edc45b08aa1ff211fc3db0b6d003e030800f047e206c1b08e30882b127c0bd408d82c602321aac49b08410c3e2b785690891096e06485530a91019e85585d2808b068438e400f8eb21fbc077879f047e0d5c0318061004a005c187880f0de20d5461386ef00f2022401f80d7001e173c20a8c43068201143cd83930e9a206c0478e451c9e390c30282fd1ad9003e3f7823f0eb21e7c1878355101e1bbc06b83bb184e0d5c378806104b60f4c40d8e47001e063c03346ef8f3e1d64187880f06aa309c39e846710360d5c39d86f100c2389437785d08e7b08fc3cf8759061e203c1aa8c2706ae1bc4030881b1c4a1bbc00783d908621cf440847e788f212da1aac02506aa03241c54355901e0094064921b073a0e7c1ab87e7101d019e01f806100c6391412783550456019c7214c9789120542623c1d509ed309e06391850115222e8e486551ae1207614d8cf8901f0c3c40d880e8beb0f8c2fa473f82c6056c75f46ef804a005c1d38c26861f0d8411f42cd831e489a046c22b011908fe40e87ef00c6206c7bf82cd1f120c3c377823f04763ddc0ff83d30e7d08fe377823f1a62018430b85d1074e311a377cd3100c2185c05e80171116029232fc5d10ab20a0a187cf3101de018c7bf803906ae009400b8ec500f2034432f8c970c120234047821d07261bbc7bb91e5034217ec2ef861d061e042c7cc83fd0681325e32f8ec501a23cc407780631efe00e41ab91710c3e47940858f7707fa0114623c3651f31197e063802102b2311a166c7ef1036207406380210cbe05641668c47829e1cd2166c7ef103a206c32f815900c63dfc1668601225a093c10080db017a005c052821d058609b232fcf3101de018c7bf82cd0bf618f430e803902160ff40318f7f04020d5c012801700460d9432f8045068a3ddc27081a1039a087410f82191f05096e2e0825a9887009400b8497184f10541a04aa1892e0ec24e5c595129710d43498c968ddf005c377482382c6208a412c07d034e177a411c0d3011d20862d782b28e2300fc0698710903f1604210481d80c2393440dc4c5001d206610a9080901f018472583591c9920161278804901b128c06480c700c20094010857d0ae617142f2921b2182112421884b9101520161298e6a9007399c1ac8e648d7b0a7c35e409184560242400c7030b751fbe3cf87590256003c3f7806106c2131471447ef801e1fbc2628f068ff706840f447ef8f3e04ac3ac47ed859e353a3f3c6f10ba11e7e007879f06c213147c7479f80c21314724475f8b2a16e22fac5f508091d66007875f0eb20da42628f9e8ebf0d7c1b0875e8eeb036c100824f0d1a488c2fc800300d11cb6163872c8ebf01842628e508eb3018472684c71d1d1cf639e85d08e87094c8a4472f83fe252a391c991216d1c7e29d85d08e3b07f486746c580c21b1430946f1804a005c2c6858b06891b6605e828484cf099c30746c58192018c030802524361a4604986228cbf0d847cc443d86b239da21dce8f06ca40e2206c5b507b717b437d43cd8d0e453c83991510012047a1d4c5810aea111212dc25b0ba10a96295852909ae13da12dc0bd0ab214ac29f828283cb095c8d94125858e1cba022c025002e1b62007c3570ebe11840318061004a008400b802307b601140078dcb1cf23f7c7a3902706d21d2481281251e3a105c23b8345084a10f421d8f8f09da13cc0c085871f7a47942fc91210eb2048a092c00f00c20414097406789e64372007c045001e1d0c7aa400f801e0d5c23083d907b60f4c02286f10e3e1c7423b836506d20f343af80c9018e096c3ba8f291e0e103420a84b708f20a940338011000603cc77e84891e4e)))) (q (q (ReplayFast.packedGroup 6 0x451676784eaa287030425e514187e60c2a89ec3c5071944ee1f98586a26f0dd418683aaa2670b044ad51318d721a948e54b3987ae0f4c59c512987ae0f4c5c250b58b2242d43905127878a0e2a83ec31520f9179e09d8174851f0a3c14685e70211327e15a8c9e943f28bc1e98a1ea24b007401883409a4f162c26b8d2698df0f8c8df4a0d98de16da4ccc9991419389624f853d013e389288fc45f1711447613190e48e77167439d51198512165c15047c98f92287c22c8a3a8f931f2422f8a129797117c5964b8d8eba04ba5c3c38507551f663ec876e96ff2e345bf8b868fb30afc3ec4b879796114c5c34aa78b22165c2c98aa6988f00c400f84d9188d445e1eb83d91421445622a8a1494a313442984a3f947e29442528a48947f12a42538a3ea227239416088c6a21325ac1608a0a9f2f13042638f969f2b3e5426290369393020c4e4510381820a0a880c30b0065364e2c58d92a1e70c041c5471986f21c62869c49d21a52e561eb83d317292e761eb83d3173943c624e811508e2108a82bc13b20ad1a7e34f86eaa1cb350c85b50e38952438622a879ea1bb12bc2e950d5835e0752869c47310d1433e29e905ea1830c041c749bd858a26f2858c053014921a608a8422909f213c43449698a721bd2434c96910d13c862538f209f5f0b3c8cf4a0d9f5e2832855c5ad09be161a854c1c9038e2372852c49d0ea1423e2c08577211d424624d809f06720ed24c7c2c5131d235e0e488d6a11f07cc286508b838a23e2842d05b0b694196238841ca057037c0225019892a0fac804c05d00b21082184c5370611400e29b838d071e0f1c63883089feb072449b4fed899e18c448f47338b221ccc7064feb9a8e3e9232bc4550cad37ae70690d31d19210e18c8fa70d9f37ac367483d908620f27a6c1c9038e233241ecf4d1079210e15f82c71085212e163884a909f0b14163884e9faf116418c840493330afc4cc4fcd80ba0d127e5c2c513811036144840c9f930c6c66149bb858a26ea7e2c1c520b93ede18d8f5f9ebe1a9c2024999858a26624c9c2bf058a264a7d7c2c112d93e8650182c112c5266e7d082bf058a266a7d0c96f0582283a49bc1c3126d217e4af82c910bd3e660e388de9f1300740fa4f87859221527c1c4a90ba53dfe16488669eef0b2443246598cb21bea7b6c4cd0b264172733c2890b4217b2349c6930d0a166c1f084a91ccd3d8615f886490b30b144ca4843858a210a41ec83d058221627afc6731f493d5618390b0861300c400f83089e9b0b0c7a64849858a2122425c2c5109525a616489689e9b0b244ac4c8199021432184c3090602311a7a4c4f70a3a0d0279ec055014d3ce612c82449e6f0afc44e485d90ba0b0c4fe4f33838e20ba798c44d17dd3cb618d907a8e4b0b1c3924f2981820852793c5ab0a193c8e4f28ebd858e21f2450c8a11d793c862548be09e3f3c7c4f24c8f89360ce46474f1f857e2ab23f9c00f0fe51f6600787d89e3b00b410d4f1787c6028c6424f13857e2ad2788c28905313c361968770990b116c64285ba9ddf127c37a4ee98b3a0b3c2ea4ed586120852642c49f0dfa46ac642423f89a2164c11f4ecf8d0a1b3a762c3c7043600c410a4ebf90ce0b0c50346ff9d1a1bfc38a48a1858e0afc4504ebd90da0b0c50648b7858e22da747c3c70a9139e637e85b68a6714cc2c887329c5739e47154e498b823922746c5990ba53a1e16388c08903133c2404a099a1615440fe850080bf01cc02f489f913e282273cc2c7057e228a735cf87098a400a5e2c4a709522f125bfc45508be2dfa707c3e31c1d392e1f18e0f0b22392a733c40506b210d2732c3f50b0d398616587229cbf0c6466186fc9cab0b1c44d4e53899e18c2727c01f03b5392e84785b69c830f1c2ad4e3f84ee092a71dc9e9057e2ac24c8c9910b7138e625484c89c670c6483e4e31892e0d22717c32d09ed0cbe19783b49c5b21ac1618a0a9c5721bc1618a0e9c530cec713c1d309ed1bfe37f90b69c4b0cec1da476f801e1dba370c6e10db936ae2c8905c904730bc4114d159e06131478f4d0d82660db40974cfd940a0b0c432489799fa0b1c15f889699fb217c16189fe941321a41618a0898d703e408d4b8d88b2116c2268b8c910327a416388808ff31fe461fc4c1098e34f2617c2bf058e21ea44fc2bf058e227a394c2c70e5124a62c8859713c1208e40689e2901f116c2268a46901b0b0c42b47f99a72131470a47f7857a374a3e4c45908b6287a046c0df01191e8e2e58daa8f23166427f478b81ba43523c4c0dd187d054e12b8152829303740a444398b2a10e2048c0410121072e01d81ca8e17035c3854785807e30ba3c0c0d712511df612a91c88d8700dc361477b80ba203a1bfc3b906fd1dde0ca8c968ee700fc4114771893e084235bc0d10d6d1b9603d807f1a1a01f467e91f31a291b162e28155005e43bc06582150326022a25fc0230436008406390c1224a01842f2844701e6185c01285c50192085431183bf0d8a018c305824f101a18a425f8425030e022c8b386e505c504060ca81008e3b141c38e475d809642123adc2bb1b051cde1c6838b07d60c04210469789a214d2117c22f0d2e1cdc29d87c88eaf0fac3a8c11508411d3e15f87a28d2f1a5c1174737858a1d4234bc3d70d2d1cce36e869f8dfe16da34bc6970a7e) (ReplayFast.packedGroup 6 0x15ec2c1857516d6136c55d850f0aea160c2c083ab1daa41bc06581f705be0acc22482bd16fe29a623b902c869314dc0cc850f061613dc26d8b71069215ec65e43498aea160c2c0849f23be0d221e5c4a707950d262ad81f70a9a032c1e482df14d226643918349218a46dc7098bc516aa3e6c174900696e30c2c4cd4b6b9eaa0eaa5aed1b723f52aee18581990a6e311a537c79f094646941ba90b70dfa434455c8e0d15751cce1678a6f0e6629b2534c44b087e2dfa527cb6b16e637ac5b847f39f5240dc174900c8693164485b905314d10c2e1a484db0616027405180810fe612c48d347f3869213bc051830b06920e3c26d85830b020274287875d010214dc2c5821b048a2f940b8816f0fb2040c01944b189321fca1a4d1bf0a6e066427b81d10616143c2c584b10692287e2e290f48fe70fe40a687f30beb449c249434984760274051834901462d721a4c38f0102468c1a483f500660afc3b7434986921d742e481710b0e16bc15e812e896314dc0cc84f703a20c2c04e80a30af216143ae80810bea12c423b87f31b1600cc7a580fb057a04d23f9c499234a123c1c5814d20e112c624c857f01021fcc25884b3071604fc0a691a68fe715e42c284488beb2d742fa91a30102287c3f98f4b05ba0af48d98a4f2021287e2bc85850e46128c224430ba37e0c2a1a4d0170ab50c2e2c585370332136427b823b06160d2450f51fb9f56403c174905496bf052c2474a1f8146287a185c0a3093247ec18583f316b92d565aa831509522b625aed1a3235a0afc51f8b5e95832b043cf84a31c2612a45ae51fd944a0f4c50a4b5f8e462d7a8fdc49923f339041c64a1f8bea468c50f8bab8f3e0afc25389ec8beb2b045d585f5165106662878198a3ef16b47a58586957f46cc55f51f389522c02876c03900d52e8e0c0922291f72e8c47d4f6b9ed6395c8768faca3df117c56251e7817e0b7a8ebd0cb0ab546de4108476833306648ef91b69ccb16bc73251b7833214dc2c591b7199e0c041d081b90182486c4e351d192f20f4c4bd4f4b85223d2a8dbc5370ab6066429b858b00ae432c054849f202f153406582df011617427f9c3f123493dae8eb91b6833313cc0cc4f4b852600ca5d1c2cf12092d8e7b58ff31fce405c8fe8f4a96bf2e8c15f83d31441066605185370b1606646678301093a0d241c74b5d96ba2d7c3998b6297cb07dc34885d0879712a45f241998a6e162c0cc849d022a0f2c2e846e1829a124a1e5c08b239a05d20ccc53723ce091402b80a323a21d742c58341006207dc34885d102de05c424c805701460d041818025012e1d7404086e109460f2c066819902611b8618681310896468c3708723235947ae06e872e8e4742dc38286990e4613228f3c23300ae028c8e885370ab5478e3cf8abe8e470b9c39151d7840607f473151d3829605d28e8c53723a2155c12251d18a6e162c2a6821b01960f1c01882df0116271c1a04817902e129440a4a6994d2174a8e0c49d209600cc088841ca23f241415f88e2943f0afc50f4bdf97be116c88f51bf967645fe15f87c8949f45fc5794a1f949e129c50f4a699dd2129c534517f95ca0c545695015825205ca65bc5af055d2eae5d182bf22fe0c545104ba3857e28c22fac5bb161e17d48bf419983322f2c16e46e18dc216ec5c4cba307a62f0a370c6fd23561b848e58b8907a62eaa370c6e117711b4673e86d11dc92f2e65b847696ab2b242578ac694cf0b3c5334b3b97962cec22c8b549797116c5e54bdf974611645ef4f91a02a40041748f90a36f3f548768e6ca36b2afc15f89f68fa3028c3e851b3859e29ca8d6cae507a62b4a5b5c4a716d503f607d80fd0b0d45e62c89178a35312740bd51a78fb200ca60ec49f1839469624c848ca3472ab41e98aaea3432b541e98ae6a31f445c8c7519789521ec250fd197216a287a8ccc9fb07a627f28cbca2107a628c2725cab51562392c560519587f2123a5fac59317e9463e516918d87a628728c5c3d9172a2dda7a7c2c50edd38d671a83611e9d46264fd9187899e3be23aac00f0ea9461616287548a6b082c29a518384561b4229ac3750a694426267852ea0c70f1c83145d78b36175a4cbd109132d46066a190a2a2ff2d5c15f8a3ca2fb0b1451851758b3645d42e951798b36167454c5105862e37ba843c455178d1fbe84382f489bb16ac2c384dd0fdd175e82884af220a175a8bad1ad086d233615f82c511993f162678fc4932316444c84225844a1392891c251224537e66fc86faa2df0c34878516d91f20b1446f516b858a28f2358c2890b3a1ac2400c5390769089633988008443088437486c921a236f4112915ca2c7069c445c24d111510362cb840ca0b716d482d8dbc890f09a42438dbc813f027c20a5063810e418a46bc1c711ad292e14485a30d6126ee4dd8a4aa117270c1628a589f333e64162908a9f333e644b74969893e25a2370c3d3173108a609d847e8443133c2a8822104521b848ae5109857e44224cbc99714152f8e25384a917c5457e08a8473083945762678530a2af0b144df4997858a265a8a5c3e31ebd452626891478b42079c2805133865643c225bc3c5096d3d561e38f5504291aee35d852ea12b00c41fd498fa266263a42cd09510b228124c7c98f13f544ce15f91329f430c64508499393263e8284ac2c12129)) (q (ReplayFast.packedGroup 6 0x34c3c2414d893205321d7c49519b10eb61d785cf07591e2e0c08b5486ef0d941bb468f8f160d8483986bf0022000c3474c71809e427a608c27701992fd636484ea9757016c1a04a69843609223ecc4a721391d4604b8e3e8d67032c2a443b38102021c1d945379e963992158c0e5015108b688585fa8333066429b82b1093a1d54287822c87df0fac1f790be845b1acc3ec822d03322eac53481d105621b340e9849d0ea12f961c7808a975708b41588199093a0ca429b858b09e6092412585d11aee2eb42e2838f0d210ac628781990562127c29b83b5045a06645d582b1a35a066429b82b1093e0ed4116819905622eae279849f0a6e162c5348a6f897e1742399c0cb071a022a158c22d03320ac439981d10a6e29bc0e885370b1618bc5f28d9301964002399ca690a6e0924042858b09da1ccc8e285d09583136c3994abb859e2752368cbad1cfa3efc36881ff1fc50ac632d86b309320ac48d18499175529be10d824694d314dc12484f7149f136c10d499b8b5e44ea4ccc10d02050ac65ef82b0920b30445fa4869a262383a116c6b31c9608b4816844b237e0cdc43447f386520fb4210422d845a392c0cc8537205a1d5619b83b4845b08b435989988e6714dc76a47239fe237d47d9430b810e3d22116c22d0615122e2e2873286171acc4cd4309859e25c2116cc710616392c0cc853707620664725830b0a6e08b427983b4845b392c0cc86b3149e0c2c2458309010e14dc2c583b51c4a13b41168977120a070c4f1422d8eaa25dc39184771da208b47dc47238b8a1c8c399cf4b20051c8e4bb82bd1f6a08b4766448b8a1e14dc3f983750761099e309808b04ce17ba185c6b31336122c3598cd30e661c8c2518ff306161c8a399c6b30916334c8f184a31fe640da245c6b319a6143c7258199061229bc4cd9127078e122c391837515761ccc77d830a891705dc1ba848b14d22f2c560503789522aca816c6b318e2466416291d0a02f02ec13f4d938a6e162c2e885c524360e3419383b498e30afc1608956949f31c47258a4e98e31acc6c987c91c96066429b8c710761364e35990eb0f9229bc0458e4b1b2505360a69194a0070fc482750018ba2471c0bb4491827e1242537c309071529a615e8a6f07e229a2725c6b3093e1264669c99b19a626625c4c2cb20a91f26060827e8d67066429b858b0f9212742e88b890a6e12743594c7186120852385c0430e151ace2c585d10af612fc35984f68f93066429b858b18e21f242e886b3171309e488346b382ee05ec5b986b28f9331c40cc87c90a6e09e412381d104351f265c487c917bd37760c990be9713127c24c850f1bba0bc41658b889bbb127c24c82b51bba392a62fc02d18bd31c60cc85370b1631c42e8857b09ee12fe25f817702f6020c5b980f92326016c0458f49860200ca709c38f09b20c0427b4b89971243148d64c718332384c5ef853713b61f2624c849f0f9231c48d64e139c26126424f8b8997120ac615885ba9dab00740188f489c2714dc0cc89db1bbb126424f8e1296ab03bc08f49db84f2092a296c3c113b506b606c819c833306642c58537035a12742e885c50af614b465190030332162c29b849d0ba2022c2bd84f700ae328c5aa87dd1bba02a25aac1990b1614dc24e85d10eba188c03f808b0bde143c172854f05d6184c8b38267043a09147c88d7716e6182c8b2824f22aa44ba296c58b0a6e06b424e85d1213215f424e816b09e610820d6c1990a6e06b4287852d0932127c0b88ed500ae0d040188f910a6e2d540dc4ed58a6e143c3ae84f709b63e4476a812e9f2309e410d82449dab1d7476a4f4f856a0b8a76ac2b50262112c76a42b185621bf276ace131c972ca41588aa71925384e669898b93ee0b144c54cd398e227941e989e698e30b144c08825894e42d232dc45b23dd14b629b875d0b1617442bd80f50bde13dc667808b05d6184c32d852d02e9099e86d82668cb7333c04590e716e641e4051821904cd06b6279875d0a6e162c0d681710ba203d4296c5730afa04ac3138271888a2dfa0d6c50f03321d74138849f035a09e417985370fba0ad417180cb0a9a31c2158d1ab15ea2c3c56a82b115cd06b629b81ac84e347a402a82e50a6e153c2c585d10b8a185407a860f0a5a011c66981d5043a028c13c90030c26022c311824d23b60bec305817522ce439c13880ed104a196a669c17516e700c401685c5217e439c0658b6ba436022a0d6c05516d506660d6849d033214dc2c58cd316e615fc2e84cd3893a14dc2c58cd309ed2dce0d6849d0332020402a8b7303a21d5c709816b08420fbc82580c7217d1d46825875096e701540d6819903aa00b40d487571c2612743ae816b217e10840c9857716e604ba709cc47035937ae2be85d0988f127484c4bc5893a21a23abc49d0ead2dce15982bc96e339f480082011fc52d8e0fb8cb696bb05ac09c4abba18a2662527c5c51b251d567a78754835b06b429b83498b16287a185c2c1095225fa0d6cb71093e0d2455d830b0332143c29b899b035a1fcc1ba83aa8fe7392c52741ad933601540ea81a9035a00b48f48099093e0eac10a906f01960f1c13f82df217e45fc0ac8b6308ee3e443f982bd16ba47ca5b1c821057a2d8a5b8c34900aa0c2c287853716d702a45aac0e723ad0d261a491a3093e162c29b819909ee) (q (ReplayFast.packedGroup 6 0x2ec0408085050a091a760c3e108a2101a4b9c53d1d811cfe39f89729d83126c19b83b28d770cc4371449186f21aec23e40c58b8a03140618087010612426e6c54120bd209e6e68ef482c33b047ac81611e011cd639a88269fe7105c1a24a4b8a761bd236ec3e506f2292c36e852e903f126c19b881f16a91ec601783f718a61ec42464ff1a10a3e927dfc0a30a8209e4883905e9f670ed41d8830d06ea33527d4c11508313e9e29f8cbc9c4f14fc19e8e269f2f09247cac0e7014d3e0626d81d116a928be5178a3a9edf0d846ad4f5b8b1616242954f578b96021404082470ea5285652283d9142928be18d8a2e9e9300a4042801901021e8c3a941ed834207fc0f64f3f97a6071c49d483b9182071c41d470180ba1c041a24f39898e3092784c44b02613c1e79385229dff071c41c40158896041400a81309df7131c68b4bc7978e162c2c68efb11a52f1e2c5858d1fe909c62c585890a45005600a8403098e112c2b485890b1a15bc696836f04e1005622585690ade0054222858b0b1a24d45e381c71465005626380149dfb162c02781db0356075c2e5875d0c5e091a00ac44b0b1615a42c4858d0ade345c0278cc503b603bc0cf81ab1a3e01f4698844516fe0dbc69680470aa60be400a4efb838e26aa779c2971ed93b5686f84e29da30684761c24f03d519e687e867893930e841a3474781ae11841cb8746901303741bb4731820a17342c4858d13921cc4404437d8b9a0df2214c42b0852381275dc5ad056528362688a0c9987082c79c49c784b219ea242c58d138d0c1e183848504290aa66618c928367161c28681b305511bde00e86f685530aa40fa4e6589360cdc20d45378a6e00ca725c5c7048a099a365c2e904a21b2a707c3e91bf316bc22247958b1a17143ca4db9894e1c823afc49d0ebd0ac602582b09ae3255c0e388ca96d72dac180808a99b316447f5445d9f4e11748424c37a0f60f84846481787ca36e240ac3c90a91197661b8815102d190e321917b0c7a19748a64c7b893a1082371c3e90dc5312e2e68174986f058c40b46198306038430c49b98936108a413c8271d5525ce7578eff02ba3c22413cf0702ba3bf240bcec302b63aea40ac1611eb5204e4a688f703922372405c1c3038a295a403c80713ba070c4b94807838e07144aa47fd835e312a3fac3c521791fc623c81508fd716cc29544478d8a111a3f4c2570d191f9617e83bf06a11efe01b806a8f770dd424647b1832a053a31bd10b0c6d1946328860c8f5b3e5c7ca47a1836207d23c1cd4f04d21bb238ec71d0bee13da264c53b048912ae25585d284eb129426441dd80ba09d40ee477f87720f723bcc5c509321bd23b7c3c507111d9e7f5839522111d7e825841a8e5b0ef40c8912285db0b6417646bd8cea1c5a169c19105a61af2394c3f50889069e85b9055216a447437e87030322434433a81a68d7b038c1de90c88cf7133c339867b1c1e1392331cb8905e60964872463980ba0c2a2f0c24f1ae109be36491ab09d60a5c20440158d160052116c0e304de0f74329866281e300e4078815b01b20514116806a86b70f0c1ad4553877610ac1ad4461877e0bf41a743e781e205fc0a24125986e1dca064c4950ff9031e06d806c817b036410780391371005e00b80bd0f62112c3e984a90f3d02f605e84610f9902f600b80bd08ea154a00bd0690fa6041406480c7097a018c01080170046049408d81590f6212a487d846119b23fbc7ab800f1f5203641f3878304ae1af4397900d1f9e075410e823b0d863bca1f3c4a9132233fc4034125824a1dfc3bc412587ce1ca406480c7097a1d9c2f08461024917863b382c70b3611540318fef1eae410c216875f018e008408a81511ede061c2f043e78192031c25e83eb092a123c06380210f32053a012c0250f420afc3b3406781de0f9c21b4025804a019a1edc2b5026d00963b780250c7211542bb844b07b61cb43ccc49d18f51e0e0318fef053e3d5a033c7830c721f4c2c780668f1f127408a90648f0700943c1919710291e0e25487d28eff0454396476f804a1de43c784a921c218e23afc991053e37e43af419d81b206748b9806a8c731f342de86388e53205c25484a71015154e00785528c73018415d81368aa71fa425487f4824b045409240bd904e12a440940259cca16ac3df86390b561dbc2bb877f004a02f4233841a817b003c24e8728804b003c3bf85a70aa6461400787e5004a0f5c3f84025804a005c1a1853f017a066405384f313b5154e186800f066e154c3f5477f8192031c231844109760ebc18683310aa61eea3b7c0c9018e1e0c233844109760ebc186876f0662154c3bf46399c9616ac73287bf001e16bc21282e50b1e018401080170262041408d81590f5a116c2dc86390dfa46ac205830d06e61e6273ec45b20fd39962d387cc8c73018c0308f3f1cd23e0406c8181033a18e48b8913500d6000c08f4e4b801e11ac3d24e078be6381a34fc69f0aa138fe218868e9c531b248688d0b1c1f45740de820b0489282626687130e2a1c5c36486af0be628226fac53f103e13da0d3c5931c1a134429890e5078214040d380e311151c3617c870c9b2713842914cd9884a0f6c2268806811b00fc046452d894614b260ec0a31839334e24e915e994715047144b558a7a328a406c2bf1019024606a80908f0b) (ReplayFast.packedGroup 6 0x8cc34e8da1098e347a34ec0f100ca162413c838901420af4098858d004202d40b5829b043a068c35f8d29198a1a7467946bf8d7e131c6f446bf8142068c07880650b1209e41c481310b1a008405a816b057a0a6c10e84c719ce343c34ec6410c4a45643be444986c2372a1c4c5571bb503c6050803b04f20e2406e806b0bf244840788c770b120af4224829b18b231941078c5c8893162415e829b0256321c62e86bf18c903c606e8389014200ec03585fb22c2019410e8d97153e0e4c1cb844904f20e2410e86c302b20374050803b00d617ec8b08a9f1b2e17e489080210b12163415e829b0d3a03c408d812b00b634b46fb8cdf0d7f3cfc35bc181024503c61c4821d0d86056406e8d97072e0e4c050803b00d617ec8b08a9f004217342b78caf01e232d234ec159072617342b781631a6a34b4078c30101e111262c5858d1b8e373c19f8301068e016c1b58138871f10ac00a438986ae14ec05081bd049209e410e80dd06ca0da41b08c7f0712162c2c691e5071e1e847018df31b960a6c19f812b0726338465881251a610e3e2c48d731b0a0af4095829b193a333461d8d1a87130d841b283570b16163410e85fb22c21adc1c9833f1be50d9e64d8212826b01741a3410381a2365a078c38b224e0e3c065814f091d02d6029811a815f015c2c5858d0269028613c80a101b2034468b8b5118c9028629d80a1015e02d411d8f6e816b3dbc1ab90690e8902be05080210b1a08740818367015e34b463e86c302b2058c6218cae815f08c43d185cd0b16163429d821d00ba0d1c1c983b1015e365c63240af8b1601740ed80230b1a08c43d183470726008410e854f0712310c6cb8c59007201ac3018653098a0f740578c89016a3184837847901e10e2610e81590d86155c64640af8a9e13141ee8c89076e065405743678b1a345c6ac8c690d8605640b18c99028b016c08d41038142162c2c6823b1ab2015c081813586022722081c0a10476356402b8d170042162c2c6854f1abe040c03580391932046c051833f098e0dac6b141038772162c2c686030ca6131c1ee8d6307260dac19f40a184f208742a7830d007a04d4081823b06ca01ac8b8869d01420c446af40a1847601ac2fc80b9004216342628d65078a05141c687710142046c3bb8c9906f633da0a2c479091233dc0bf858d00d603c42fc8c990172014c08d8159028a03cc6644103843a09e409a803d061a00842e6858d0a76153c1da810318d20d9411887a300d6180c32984c5191232341e4831119060e2423c848918c205dc0bf80f118863162188c3950efd040e10e8365007a040a0a9c5fb22c22a7a09ac03d1a2e2d441b28c650207475454f40af8b1609ec29d8671247a02046d140218b1635ec05780210256040c090cefb1ac5040e84280dd0b1a162c09a801b005e0d142c4827900420d5c15e829b210a03b40908102826b421413c858900420af414d80af01f2037408181351a0e337c32090730bfe0da44e7413584f2162401082bd05364214076810306ce04864e785f922423cfc09084c71989040e13c858900420af414d80af025603e48428d0f217a339c36a89ce8043421406e8cd7210a162c6bd8d510206008401386711a4a0194076802f003616242c68137026a0d146e383770bf2448435f842508ed040e0578cd701f234042c58d7b1aa242140168103032e375c69280d91c7e372a081ccd70ad215c41568dc303ea35cc0ff81a102a502be18885710ade040c13c8589210a019409782bd032a02bc2c68bcb005a0c442b8856f0206064c2b482790b124214032812f057a0acc28b81f6862303b42c58d7b210a02bc01080270ce203741db802f003616342a783111932332401c844906ae01ac6ad85f90c06448432982cd07ba35941c983c5068e357c1ca8d5888930edc2c585690b1216342b783451ab20d941bb86030ca60f741ca8d5f08ee0f1422443118b16421401080270ce20374017801b0b1a04d41a28557062138761bb874586c237ca188c5890b16149c1db84f91bf61db47044135a10a00ec1db80ed005e006c016858b0b1a08742a7835700d617e42fd86032242194c1ee8393068e155c28b81f719de04d46be8d79059a0e546c483c51b0104d631e803b0b1a07fc0d081cd026a37cc18d83110e8a177a09ac2cd1bf638741ca83c51c2102be784908500ca162c6bd80ed04f2358c01d87f7053604d467380af023a41cc2ff90bd01ba01aa85ed085005e006c2c5858d06ae0d141b28df6815f0a6c05980af031a1cbc6f482a71b091fde2c487f69e1342140328f08a13b3cfc00a5085803609ec84280770aae0dc484e909f9a4a131c6e9509d8b1635ec0938e192133426479f8cc90856356a79fc5890b1a3cfc226845514753cfe2c585890b1a113422a8f3ea13300542638c94885333847018cb108520052846c589057a30e2842c55718a941fe2628c5085470a8c1ee4d35872e058c69a50799aee17dc12447a38062007c3d14c339866048a834c5cd0b16163419f805d076241961808344a0bf03744e783771ab1414e91183cd00220d3a71fc3bd1c7d03fe07f814ea09f0b3c530492391ca3d34491443587ca10d281bcb35057e286a67accf5239540b615c82aa828703cc30280b9028540360748ff580a201da7acc46d09693c0600e803106891c9e29d87269deb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e42a28eb2839b07fc0d0803b00de073431f860080db07b401d806c801b0eec0c0835f08560f340069052879b0d7c1e649d3878e31921e6c18108560f3236dc3bb06b21b6a4e4ceab1d3e093c2a983b71d660f1c1e48ead1d6201fc17e89d318fa45448a78bcb069d25de75983c91d62067c2a983b7035206c474e8ea1043e31f444548fd9d4a0a6c1538e9712ee3a9a323c50b20cd142675583bb1d36341c2a985091d2e33dc0768ba28a13154c74b8cf31a563a5c68c8e9f1a6a3a9414d8d331d4e3aac2158eaf19ee00a48a891711392142447e82011a3d142668c8e9f0a123a6467b802d1652191c75081a1043233e474e91dd043a0b948648ea29393079c1a58071139134ce74b8d191d3e33dc076829f1a6534d674b8cf701da34ce2f48d2b9a563ac42848e99005e01fc75683c509120852695ce97031e3aac2188cf701da154c9118d07805a01f468045098a12341a68fc12d1c41142668c8e9f1d2e061c03d8eab19ee03b42a983bb1d4a17a414d829f0a11341e74b8d191d3e341c14f8ea7053600a41714d079d46077c60d8d069a3746447564d19805a32bc0fb4d079d2e01ec0c380ed19ee17a247ec8fd1d45340610d8ea099ef33dc75949d386c2274c7104cf799ee00b416a4cf79d3e094c78e8ea099e7060474d4cef831a45c42a98c5d1d4217e4004868d04ae3a7c2858d7692ef06342a98cb519ca17e48b890fd224204740088eab0776084c62e84f912ed33962a98cbf80d60d847554cb5831a001c001803b023a3a7431685f70d1613e4536c2131d551dde75381831d3506ce10080c6820304040d943cd879a0d3a014c0291d55154e0708e9a8a8f0d643b140299d2e0eec0148e9f02fa3a6c070854708623ac40cb81951d4e3a646998257053e32fa2a3ce9b077603843478a6c898706dc10d41df81be3a6a014c4c31d2e3a6c710855301b23acc16a81a903623a74750803b00d217e43009121225a00a475381df0a8d00a60be8193005234cc08f44c39d36154c26181951d3205cc0af882c89873a940968eaf1d36130c75845539d2e32d465780bf03ee07ec00e829b00ee3a6c1b88b971d5e3aa4755877720ea154a66fd0750245151e2a38ea299a310c41a94ccd995e07ea65ace21196a3a741018ea31d66151e06585570a16151a65fc07b0bd132d62fb8caf8a163aca654c7a100fa3a82650c0dd1a31325674b84311d6207cc641c19705c527264e48e20805300a40118eab08623ac43e18c8301d532461268c831d4532260d48d2a93670ee417d838080db26cc0364c8398363aac74d80e91c42033c06080bf0d1e10c421284bd1d6131f60c28e9a98cb018407480cc98c3060c128868c98bb01f412a915098370eec75549d386be274a5e5c4311d2d2dfe1758ea496bf3e2403b4307878a0c1a5a8c2a71d492ca603e8c90957f0a6c546ccf91d3129b67108a6b9d4a04b475784c71d35274e75789c9825a3a924c6cc5b18b217424bbcd771d4123fe74d817d03060b8c7534509a3723a9a282c5090a091fde04b817a8f4710743cc8ce48f2714e470f478586b20d84744477f898e13047bc474588b62d32160c0a10582278a32ec65d0f251b5655b82cf14d51afe55c82cf14d90c264bb830913190e3e55f8b288713274c22d89b084f712645af40a1857e0b144bb4063893e0eaa010c02100c63094050806304f604b464a8d39198a00542158d3084f7018c69240d39ac633246ad838f1931028603181271a49018e010827900c60a6c84680a102521afa050c2790b12018c14d82bd195208740508c77004242342a78cd70f0a18343298609226a034c2c482bd0b1a1e2c26384250fee11dc1b683571b96371c1dd88fe814309e42c4806305360af46548021211a09ec11d804b1aa2427454687f680c7008413c821d01421b548468c1f00c604bc60d82a71876083c61e8c170c4a08cc11d915918621dfc61440638ad215c413c80210daa42341c4812b055a0284031827b0a761e8c83c81f30e8a01646154745814214ec3a247a3810231543e1907e8dab028436a838904f614ec546804b0e8b478412446d5809e099234ecc41015e31221c4c69d07111afe26387f68d3b008435f812701421a7465c85690ade111436a469d824e162413c80a1057a0a9c10e874519ce1a746f4820f046608ec3128da11ac645643bfc1a30ef91d160938015084a1b562c4858d16fe01cc84c82658b160992050c21d01421b543a2877f025a335c61d8129025a32a23bfc12d18ed1d1636a80a104f2087426387448eef060421581228e8b15a42b887f70d3a049c15746d5814200842b4857104f208748468c1f182e0abc61d8c1b02561afe2638c4c8d3b321c6738c3b197103c607785e88143155c11d802118aa1d741b88e191bb6049c84c40218b1209e405080f104660e2415e829b00420a9c34e80d90aae363439782531b4d1a761c482790b120af401082a7053603c411980a11a3e346c12991ea804300842ab8d40804300842ab8cee80430e2434e812b0042155c65f402181b2028435f81a300fa15c42b482790b120e2415e82b300c60a6c0788081007600842c580ef041e189483985df0bfe0bdc03583570a4e07cc01980571c391afe13c858907120af434e812b053603c411980a1007633446508d1f041e036483985ff00d60d846cd469d81e2) (ReplayFast.packedGroup 6 0xa448554095812a0cba40ecb8b09522e623c2c1d703b606ac6f341ed891207b2337c3a1199e425c40d41a380ae0c041d0834282db065407c816d034516e62bb8d6c887710ec1af8784887710ec1b183691d0911f61b7877085530c6c22d82a880c711f41ba8062886f14ec24242a18cde0a821c8c2bb0fb9019e24e86e2808f0f842ca845b0b7239f437e86fb23561aac760907b086e019c02381810212038430f8390902b01d43fbc09701d51fbe29c87948fa70fac3c74333822e0ccc20f41bb83e606ea3e8c59914123a323e6c3210835179e1f1909308fe04142f34793899a451a321c31b1e5a3b3c27140d583fa068411580d50082190a3bec4d10a0106160c28183132112ce5ab8107114509ee259827a8ef7070c0e28a548eef14740cc473d8936106a39cc05b1fe51cbe37882ae8e37133411a46ed8d5e451a1eec3bb07b91946021831d0ca2023a36cc2b91b051b5e22a905a8c9b0db419f425b879219340cb8177214e096c40a80831e9e1fba2ecc6ed0bb11a3e08c84172201096e0cb864d02ee05ec8c982cb0792096c25e82e30b5e362c22587d3218a1f3233fc3e10b2a42ba12dc64d04b61bd232fc3bb0d1d193624c8d108aab15542e84647829e05540ca848c8447022411187228c7f2864310ca110c030c6c50945d384ae07fc6504553878234fa284c05900aa05e2272c53b0f29054607c8150896f014c053448388d611121e6d18b172a2eda1bbc4550cfd09b613683771c8e07fc7bd4377840607f4722426d9ee6390c1008f7084ab14ec3c942538d92199482084e4846b0c6c27142318c9a36f2114c3f3088908662a0824a83e32f8c60441ed832a12da0f5c5770b0a0ab20f4c3eb0b22331c210844b061a3fc20f2c3e91cc9077e19589b8836314fc27b41738686015c0bd4149845205d2058c4511e5901a67f58029861a1dc2009c56919c5002e0cb84bc801315043e840078796174a002c3a12181000e0c981728003000414d8005199a3a7a000ca6b002603ac0008e970026000c6488ea08007002475380051d3e000c74b8a6b1c42004c0678509005206c40038e990dae00d401d8e9d04620752004c013000a3a7c0018e9714d6388400080b70166033c65a8eb300d217e4677871a800f355c10c90bf09321fda002cea51d2e29ac7108013019e001474e803b0002095c753824f1d460bac00185090052001c14d86d71d32355c86690be800f0af42e08130800b000412b8ea7049e3a8c17582531d4200147594003800229ac71080031d3e093c12b825303fe3a8c7598ea71d423a7475282eb000b155c11882808007000405b8a6b1c42000c75388fd03c9000e00080b70005000660d800b00023a7c001cb511d2e004c0678a6b1c4207d40fd8e9b1d563254347400180063a5c00980cf14d638840038ea300120b9400085ff0c0218ec8968e9b04da060416481ac8003000c00980cf14d6388403480b100020012004c0030016002400280b199e63a5a002c0071d46000c74b8013019e29ac710868d22a2446c3ba85f922f6001403881eb06963aaa004ce970026033c5358e2100f602c474c881d21ad001e001800b1d2e004c0678a6b1c423a6c0c090d71d4a0a6c175800700f62a32003ce9700263a6c0c080cf14d6388434685f90291000e0058e970026033c5358e21040207fc7518e9d1d4a0bac74d818100121a348a885f9229e077c00380030bd2079c53640099d2e3a6c0c0807b157e00220efc013019e29ac65f8e2080173a5c00980cf14d63884753818d00163a8c0f48e9f053e1cbc0ef8e9c83d307b475381e594d638844d08e9d0076004c74b818d019e1e847508c5d22e23392005c1ed14d6388400582030402095474e81a91d3d002e00980cf14d6388474b8ea7031a002c0f28e9e801707b45358e21001600ec4d08e9c80173a5c753818d14d6388400980cf223607b47538e9700fa00040058ea103e23a740d58255046a17e488681e913423a7a0f4c29f03d109565358e21040207d474f42358026033c53580691c4107c60f68e971d4e29ac710820303e23a7c14f873883e332a40f6c1ed1d3e29ac47e8e2083db0a6c74b8ea7031a004c0678a6b1c42079439782011d3a3a8c0efc0090d1a17a42fc8003197d00260098e97019e29ac710807d00123a8408e877b20e63aa42ff837682933aac1b0807080df115422d8b4a8027004c7554023807a0d94037401382923a7c5358e210046080412783bb03be0d8400984f91d6627242a641a3890605420a4ccaf004600a40fb897720cd008e75181a31d5607b401480231d5a07c4750808524223a7c0a483cd0469052674b8a6b1c4233cc0a482570c4107c675581ed14d638840118ead23221a2486c82551d3e094c0f88149053623fa12ac1a30052191c7594023879a008c142423580521b6491e4023834600a404392111d3e3aac0f680cd00463a5c68083bb0aa63a941758ea70eee0a7c62e917b03e1068e75581a3046a47c47594235876e07b45358e21046a3a7c74d80d91d660f241e382551d623ab48a7807f1ace18865bf8ea684ab29ac71083c71a3508d611a85cf195e41e211ec7a11342092211ac6211d65068e62d8c590cbe0edc5358e21043a263439e8235047a3a8474e807d03463a941758e9b1d4e03640c18255235e19543be41ed83da0f362ab8eb283db)) (q (ReplayFast.packedGroup 6 0x322a0f2c46703c9358615f89ee86430c8465d4d5f9aee17dc12246f183d61bc213dc3f104f5232e47182c5119523be46b88ee9aaf02fc8a14d418b1a17141f585869a7f16346578cbe998333043894d35891a17342c34815819a19c440a4d3388aa24d2493d1c313e523e647c82bf124d0c9624d8339083a106c1928a6a8673126c1f68caf14d60ce42114d2f897a06542494d2b848a22541234d1f804243a268dc15b0e9934660cb80cc808f12a40234d0785260aba680c2c3058e281267cc2d9019933de004877100ba4192679d12916e933be0828c7a99cb2b4c671cad515962b3c267859119c53026051849f02ed05ce0b980a323512ab66048aac99c71e944f246618d8e19848ae4cdf995e10721caccdf072e0e5476f4cdfa0360e647714173893a107421183ed02e5337665a82ae99ab09141248cd181ce0a12666c19302e921ce163887293370b1c4524845908a0b1c164895a908b216c1628844801f003c4cd4c5d801e317263ec00f18f929ae0078a6a8d1f003c34744dd801e137231cc00f0c7132fe00791f69917003c645437d801e0df23afc00f0ebd30460078c108617003c185448b801e122a65dc00f238132d60078f4a9967003c8444671801e19c262bc00f18ad1f0e00787c2819b003c0664033801e00ca657c00f209532a636991469127325444982c713f5325615f82c310b5229e50d82c7114d324e10582591c1532460e389069913158411a46cf858a25e22afc5410de9138e18d82a90aba157c36784e298e31c0c70382f298b73f2464947db838e1f6a514c979058a27924e3c541014609224b2c5f3138e1542428c37919a9209e01690948f4b18c4483473b854e1e82358c3250e791a1e3588714802f0be418e400f802e003a33cc3bb0ed918fe7e78e9303fe3fba31ac1fd185917a60f3873a8bcf129c2f345dd892a32ea283c53f090908662c9869e804b028c10c4017804a005c2358d8b1c45003e00787a48787165c34f43a9840639a21a9c84b1eee259211cc3eb0c69087e42882c712d5061e0c38ac3041f0f5c568418787a60f645714161893a108a09ec45b12bd02de05b8826820318fc51a8315145102de0b0816302b63ae2059c21f1d99018627e81a9009e316c0fa80770bee13e406080bf01761d7413280610166322405b844b075204040c3813d098e3cba09ec13d098e3ad20c3c35f053600341e1844b097a3b2409e8d60824b14e42ad41019f46131c05bc101016e049c0949024816f040462d875d016e3bb40968ee0816f04047d18101016e013c62d875d035207d4644829b1e5632440924101809e322405b8c5b0bee06a40fa84f90eba04040c386db0d0e41cc107812702523b92107c29b0002083c76541878202316c3ae8eeb025a3b7a080c1a918b6013c0fa8077019e17dc27c80b3016e0eec28385ad0536099403c813d047204a409683531a5e3c1407785e9030e06340c78f5d1f2604047ce4353877606042f480ef1e3508e61dd829b1f3606042f480ef1e4a049c80e413d8db608e434184e122c204f410e8a9e816f013c62d85f7035202dc27c875d03b613842798eb71ea208e61cc804306b20be436d8679063d02de7a9812d1e8d02ce62d862f016632542ee8239016d02ce05985dc816f1d7463840b3a3c2087462d81a903ea0a6c317875d016602dc1a9824d1ff23b647c2812918763c521a9d00f1dba3e2c0948c3b1e3102de62d862f016d02ce62d85f7035207d427c862f016602de7a0824d1e8502ce05b80b3053610ac091862d0d160d7c1a94c95a01609347fb43c3831e10c466f83c2992340f41cc8ef08a6f2fbc5e98cff181d0ea62d78445075215f42c28536957f165455f499ba096108229bc99b0a6d316e0d48c5b03ed31f6535841e98b7013c62d46d78b2a1b5a638d1e1048d31761fc83f70065316e0d4911098b3013c0ed41459886051427b4c27857216a46f24bbb8b6e1bf4868869f043e14c2506c5931419225602a81da90bb217415f8894974b2f245fc844d17b92de65bc8ba506322eea2f0c3610bc10b5e16b889089cf13340e384e6971f129c2528b8e8a5f0e542974841858e0b14420496f838a071c4b74c1b984e223a605c07d049a45425c5c4cd1df1077e23881de87eb11c466e41338b3242b207dc46b02662e2c01683f501f616ac5b14091812244e48a94c09a09e2b525e5c45b21252e8e0de81b097330af40994b95805e007c08d4b8b826604dc026811a96ff27e4448810715e92d7e142824296af160c3974b5188b62b5a44ac2c711292d2e077871091870b1c46140ff832603fa36ac6d5162d130e2bc85710afe1614261488d93ea0b1c44646478c8e124a594c9eb058e220a55fc5970b222a6a36fc58d0dbd2a368bc85a31555252e2ca83e5094a252a536c3cb181529ae087811700651df62cc877c8d27113c34945ab8b56120a1e1c3c319a10036070800c9433166c7c147b1870e1ec20d6c181035912c601684b08f3b0efc3ce49b3872a26ca199c4710665151e1dd8546941303a45af49d3810e274a160c21d0581276e040921c8f7f03443df44c984f21322213c4671c1d0d6e213835a87cf056c1f349c9856a0bb24dcc463196523f62d988fc932314ec4ed498d80c231c24bbc53b1f2112c600d84b0920b04548d448ff8b8a400a47ec5911209228e24c91d2865f) (ReplayFast.packedGroup 6 0x144c78f8315155d0d2629f8348852b1c0c33a86fd235619942c58105021a044c205840721260c341ef85610fbe171424c8d99191606c40de81d1052a13747888ea1140d1f7e50187df1e22322c5d14211a12e2ac2033c1610b2e08440338a8d105f225c62d885c80cf38842cb85b50dfa1b24033421182c2425c2cb885d0b6a226c37e8ff10d920c342068e1f0b2e16d437e90d104220b1c281c1e9140508462cb85b50dfa434444c81e986f244220b0c89d042205840f4831308be44546c6882e842305840f48503042222742cb85b70e0619d471682c307b2216c2898867105745244154211923a08440b080a10a7a16cc15e8f0d08ee1b46368891f89e61dc2368c0a3043a05640128771047a1b4248ec503132e16cc10884770b2e16dc37e91ab113a247448f8ec1020a2e624cbc50302c207a415f851313ea165c2db87030cea0f5c4c7ca2b229223a248fca2507ae291248eca2311cb0f5c51c4503923a05842cb81e90b6e1c0c33a889d11ca143c161850310b52476437816091cb14740b0486f8b661dda430c75d175a092a108c89d02c207a4430886f04220b0c41e8e2d06720f64238885a842321bc19b849b042121be4378e2d07ae2172437cd8d030d218644e816103d216cc147886e8a0721844338503105521be16185970b6e1bec82888611f5e21ba147cd8d033105860f48161051e0afc189c45b08aa28ca147c16103d20c4c44e8cfd0b2e16dc37e90d1099e3fc482d8c670092165c2db86fd23561bec1618897051e2182189c8e51c410a3e1f083131d820a3c2f648e582c2165c0f485b70dfa0afc82d81bd1fe20c3486884cf014214d448e489d857e07a214ed0f10fd505860f4829d101a112c2cb85b70df6414408a8161061a3fac44e429d83d220342cb85b70df6414414e889d857e3a8c520429d822a165c2db86fb20a23fc418682bf053a43c485285dd07be28fc7d789cb06b22882417c2c308aa218214ec2bf13d508fe14e82c7047d0ce64b98f8106723992355c3370bb907a60f48c2e881b224c630889a853b20bc8a4889c847f23948a48a0683d3247c20681e90b66280411f853d03320a740518c8507c22cbc1ec8b60853b265c1ec898e847f07a4037891f081a280455985970b6a1bec35587030cea1bf48d583e1047e41f414e8b450a1e2ce211fc9fd13f6143c144823f166928062d98b2d03320f645a9491f881a07a45588ab307c2144c48f83e1140e3aac11f491f8a260a2411f8ab890b3247c2899149169d10362cb81e9081a01bc05085b50dfa434450680a30a822d345ad83e1190910360f4806f1c42165c2da86fd23561b246de8a01052e2ac42da86fd2356316c7608b3e83d3165c0f49047081a39e22fac3eb0bea0322206d0f1061a1f4c36491b11f4a21620f4c5970b6a1bf48d88115081a331c0b0830d1fe207a442cd1331b1a2d0c5ad8d7f16c9103623881e9893a16342d981e903323abc19b853d1bd642920f4c11503d2338c206841910b107a62cb85b50dfa46c424e811503d210341e98b4283d32cbc5998b2b167a12a40f488171661084610880a09d5f27f41e98b3987b22d1a4fecb39165510362cb85b50dfa1b2424e84cf1fd6461c18690a507be0284206821113f93ab6186810502c1214618d88509d570a244f14ea99e1a0662281c4d103ce0d2c2814c2f985e278a753c1190222322a752c2011ff53a8e7d78a58923b27a462d89e692370b0c3a64631858e3cca033cfa5061a133c2cb891b00ce247431889fd055227fa48ec91f18b6247248dc4cf123618c48c489fc923724748c3891a92b33d3449181c512b1280650089fd016227fa750d14711c92c465888c5b15c139567748a5c99273a145034c61a30e2172546ce5514090a761f085970539283682d84cf1fe210e60de830d0a690a76268823f0696140c14e8438869b13441a684fe8433283464982188f630d2c3d844e388b6138a4a5c59515191ec622a894a8cbf036432f468f832643ba2e9c4970f6112c601784b0897f172425f404d8b8e29a2025c5c9009601340bd440f881e1a3a06ac24f01a9062601d85d2828706240a1422384b2088a60ec0df18c101b60ff806c8f470fbc3d14535938e14d460e4d4b9a9627ca74fd0b71d3b25943814e9b81321052466c8cd22253a664f482c512f93a5e8368abc9c43358455b48579c42215a70ec45b11d5340651b8451148521261638848907f0b1c70e883e952b16542cb8a94995b3afc1638f36913734047b0889a94d7118c65647cd88e2107423887cd14d53a2622d8a349d0b0afc55c4bcd88b62f3235fc6bf163939f622d9086952f164c54b4d978b02365c6454e69858a27ba5ecc45b17b1391e22d8a369053391c41482c51055391e16382c9118d39164b882c513a92a4622d8a909c87065c2204e3f9bce27ba4abc0bf01820b8c65940a181420b044ab4e218592255a70fc471075d38761628f86952f16542cb8a969b17362c1224e0f9b4627c2703c54113a136866d089f49b4f1acc171421f843e369c164886a9bcf0b144c148d991b20b144784de582560bc26e7c05500b205ea19ec3290679369e162821e9b470b144c24da1858a26223ddce0d09461eea6cdc0bf050534ce22d8d32867b135c19e8d3e9b2f044463d4d8d866243c2574c45515d12f3622a8bcc9b173cf41234d6d867a))) (q (q (ReplayFast.packedGroup 6 0x57c19883a90a7e06c42c084d909b60ccc53282c88d1f0b1c41b43a9875220fc7c389548753057c289851d1052217c13642c988e231f2136c9f30cb227c20afc2c9104621140af826d0a1e09e41d482f305961a5c2cb85b70df6426c88c81e708be229a1d4c823059209b426487a113221d74422827909ca143c0af83a908ce0bcc3b5868f14f22a2454287b115051dae16585bb0df6426c287911903ce1dac16388ae8ed716ec37d909b059644640f3850f07a6229a34bc45f10e509b6136815f0d2e0f644cd4697858e22ca347c3d310e509b60af83d3058e0f5c454415f82be27641e989d682bf208c16485970b6e1bf4868815f157209b428784c909ca286c1058a1713e60de434b426da22e28720afc84510460b248c7850f1322132413c84e50eba1e841d48f6b08ce04ac1368c790d1e057c5088a2b144e1ec4512415f82be0f4c42d415f82be05943b58ef6908b20b416388e707a623a2164cabd108a0f4c1648846957b0b1442b485f843e0b1416383d7108d210642088569093212442f4a1d88be287255cc45f1421286e22f8a1a942f117c50b42c985920b1c4ae4ab187a622ca556c59d155a0d2c35f4aa586d611da54ccd7719a925d632c8974951b35dc7b54a6d88b626aa533c085010202ec5af4a65810a225a330c6611b79298e579844d160128ce1eb8ade941b0f5c570490b95da2bbc32c8a649213242c1548908940f0f5c5314a0396222bba32ccde10cb24522500c91513ff0f5c48449fd899e38a465449fb9e622f4a355c6ab1532167c55246ab8b42168c5f943ff8d560ffa4e5cd33128a113449d49b984c61a7a42cc0cb029d1b4642c86d08f771eec74649978b3616645f4486390c62f024c7d1cb174d2476266850091bf116c57448b99d1a38a4389489d889e22e244cca63059e2aba054c17b015202fc85f459d91322c0a150c59d0baa0a8438a489994ce2aca44bcf970489219e57a8ab1059e2992417c3d9105d21962528c0090c70c6c5ee43cb879629b42528bfc8af315e42c2844290bb2a9c2db480d8b9217142e3808b16d620322f2c1810bc921661b28361200920be5d083d716f9207640e8e62905738d41b283591c6d1cf639e8973195d207e46e88d521c6237a40ec3611fbd206674583591d210ea61d4910f1cba08047dc43a99fb20ea47d8480380b60d1206dc24f01b509ce218865e81b7036c10091ed04e51d263a48802901b0ed41c647f38732040a3efce5b06b239623a5cb8f10391d261b283611fd100de01c803700011b4673783591ce11aee30a83590c2d10f621e874a8ce30f4c5e041f197c62fec0f8443d8e9210f231cc2f50bdb0bc46cd82e28a07392472844dd88b6117c5c2440d92e60cdc6cb44078cb216da1ffc81f12e60cdc24d853d0fe60ed402a800f1f0202940608818852b1b248688fa5226e4422137c0251c161dc400481ab1e3a18e2034c0691be9019e0338a5f057e275210cc75d049508462b0840880cf019c49341e5991209ba0b0c45118b5043e40f83371f0201a60e9800e80cf02840338597021e16dc37d9051080d019e087806700d2058415f89f5043227c428983d91e3d05860f2883d10de05820f2c067021e05842d98ea910190586050806980ce043c406859700d23882087c0a1185e019c24f8211021e17147d3410f852a0584033840d04220ffc2d981e50a82043c2898b3b057a1b4214ac59702c2019c10883ff0b6e112c14a841887ff0794558421180ce10341088597151a2af42a08e9d0b6d08460b080670b2e0ffc1084439899e3fac21c8dbc821f165c2db86fb0a82043c10c8f1716cd0ffe2cb85b70dfa43447558e21099e3fac50683ff0de5084684b821116991036050840d0b661ddc617440d89ba0584033840d0b2e2a3444b845b20b618c44f144dd82c2019c206846709360fa420d830d0f2e165c546889308be3fc2206c597212e103429c85b70dfa13745b28f171699137636480291f49103613d8727184219c401281bd0b2e16dc37e86c91b7a3882203cee91c5507a62898a20821f2d4c5058b690bda2dba033c067081a20f2033c40d00ce05842cb885d021e0b0c15f85b708be116c3818c95112e19d40f488650a2620ac65641e98b2e16dc37e90d109c21aec0f4410f881a217403381610b2e117c22d8893112e0fa419984dd151a26e41988513080e04140878cad0b6e1bf433290d10fbe0de470644dd881a019c22d88970896165c2db86fd1fd60c341d7885d0d9236f431890d10a0510360338161212e1374206474588b6288a26ec45b057e27a2206c06702c2425c2cb840d0b6e425c2d98b3b08b61c0c33a909710b110362cb874508b608467f689fe80cf0844033840d057e21741eb8e2d0a3a1372206c21100ce10340b046bb88ce165c1d7830d057e3fac67e440da09a1bf486886c90b2e0b0c15f885d113610344178ff108d60c341d781e983d2218a2f6c4d107c6399a108c21100ce41343818675057e17b435d8a2d222e144c4c746bb8bda019c15f904d0df641441eb8e548bdb21bc108c06702c217b415f821113cd17b615f909713d108462cb8c5b1ac1019e050821110ba019c26ec3d3112508fe29f879480cf08442cb85b50e0619d40338513047d101e24a86ba8423165c2da86fd23561bec033816104223aac1a48ab507c6472c2f684d11926) (ReplayFast.packedGroup 6 0x11c41e98ce282df071c4b5406f80be01bc8b690b711b21bf414882c511d2138c475406f80be01bc845816f22d6138c8be416f9352138c4d8406f80be01bc85b86fd05920c8c16281c502de0ca428b911d14590ca61628591216e1bf40e2816f0552145c47243238b2225f4154897a859339a44d283d7137e0f4c28b899e85231b2446888c711a6079618d81e484ef16dc162892882df1b2416284eb02de3e84511416fa20a180207dc31b09d501be465805f00de422c4b78f6d163901be037805f0b6609dc0b790b70e0619d437e866501f620fc16281c7058e3c44779884c81f71b2407d896712aa4524427427780be16cc1a9816f822a2414158813108e2149a07dcda51efd01be553805f01f6351c037815f82be04f609e845b1c3a0b14469415f89d6342c7238bd9216e1bf41628253080626b209ec1c5038e04f207dc8cb1c8a09b416287b1130d01be74482c514d9017e0af80fb00be17cc26b81b10a7e144c0b78e270652162c0378e1309f209dc4308507011603d43118e1b01261bca0b7c05f09ae17cc0d8853f0a26143c07d912514d2015c1488897048a025c142406f8b8a36d41f58cbe80bf09dc26e85f300be0cc436684ca80bf09dc2f984dd01f6196c02f85f30a7e196c07d815f15321374533816f089601bc19a8323196a0d22037cbc900de2f3469982bf0ea105be32d82770be6137407d82c900bf06c4533857b1f4e06c426d85830b0214fc02f8c8b133205bc53442c98be609dc32d830d05910d2622090a710410b261a482c90b75196e28e84dc80bf0274089805e8be703ec05044dd84ee16cc3bb852889670fa42338c7c84ef03ec41141458966283a07dc1450a26051413b8d8d01f50e6e2c08ea718f509de0af80fb028a137432d853f07360b2c13b8259069220a438e830d11be23f42da86fd0e061bec8d585f320a21a5238ec53f056a13dc38e857509b6341c534808110bd1a5647e8695239641ec2ea8be690530ad42c5846b0b5e0f6c20883cc84ef057c32d853f056a051413b82450416130c8f08cb706de0dac47e88291ed634ca414c5b516e21bf448990d114a224423a8c9f3034e340234ac55115e1196e32d84dd8a3a051207dc1450a26051407d815f056a137429f884089bb0cc42c584f70aea104213bc53f04ee0912208c5810af62d5a1e6c36f09ed03ee208825902be051428e80fb11fa1a7c446439ba0d6057a13bca4f036103ee15a80fa828b0e6c0af85b3082205140cc84dd0a7e09dc1528ff5079913761cd844b028a16cc0cc815f080a16cc26e866317bd101615a8115120a0ac409c439b828a10440af85b303320e6c202853f04ee0a947fa82b5022a04ba08cc49d023205ea336c08b05d603d21cdc5b3028a066420882590b16101429f82a5061a44945348089143e468485186fd0d2a46ac8c0839a880b16cc0a28199082209646d091811a2506de33689f2828b10440af875109ae210413b81b1189e3fd40a2853f0492021426b81b10b5a162c7138329196a29a48f08d411c261a4420281b6828b210429f875109ae06c42088277189e0a4412440fd81fa05123a8c4110b66210413c85288de7184c2f786230bd6182c03f85e5077240aa148d125043506ee14881ba8cb7196c6d0453187b228a2208d0f902bd101620885d0879b112c1ed42c98dfa46ac379415f82be20c45038a7082bf057c2d9840505920a3c50042c980ce14c420289ff059224521cdc4dd11620e6c5ce837907991bce438886e8cb7215c6914531919610162cb815f10521014033885b0cb61bcc29f87511c2616dc37d909b0a611bce6c682c508aa117c84b899c8cb7216c0af8067080a20c441485970b6a1bec84d88370a7e1d44709853190e6141a265c49d03623a9c6fa44058cb6211420281b109ae242c2cb85b50dfa20a41448845080a06c426586f309ae216c43a83e307ae2ed432c8bb2880b21d442d88450b2e20c429f815f00ce1d445cb84050a62144c45783d916e922be1ea8cf28a6316cc294854506d61a7c74a82031fa1101618685b50dfa43448d5853f080a472c2b083d7176a2ee48c08cc30a6121d6422882910b620c42cb85b50dfa0a24457830d0362132c26b88750de522be2cb85b50dfa46ac45788b090eb165c2da87030cea22cc1f18875174d22ce6039149180922c64c78bb6915f165c2da86fd23561c0c33a88752396301c8a48c051153144c1e648758b2e16d4381867517b645245eb8513225121ce2bd808b03620b2c5cb911901ea45dc8dc861290e31bf48d583d715b6472c56b486f9616472c578465b8cb6144c22d890a90bf14fc26d8c8b013a29a242dc8450692057a42bc2c507ae25ea422c829058a211403388478cc6344a422c831131120de162897b058a0f5c4c4483190de057a3d8c5970b6a1c0c33a87b0905327cc4188829106227cc1eb85970b6e1c0c33a88370a264632414ca2d0cb220a488b4837a292296a418c50f04d90b26560897682bf208c0af82c9158220c44bb885690630b2428e82c710fa0f4c43f47b1a292368a3b5c8b714710b2644687b10ed60b1c16447b18ed60f5c43a476b8ed6165c2db82c70e0619d41eb883111624524457851307b222923b5c9f30f6219643b591169053144c51547b187ae23a23b5c51313e11a5e16388708753223416383d710fd0b261eb89d882bf)) (q (ReplayFast.packedGroup 6 0x40ba034c82d093a0454034482f915604ba397c5af196a1cba40cc81906c20d9481d482d8a7e136c0e884f6901f16047138cae80c70c3403147a387d617142c6901921a91e566b6839a8f0f013c66e433b893e14f48004327864e0cec65a4765a0b20fba3afc9af020e214a3a9c77100120c341ba886884d309a4130896a82df1d4c0b788da8ea707140e488f48e8b23bc46b81c512c51bc62d485890de20aaa39ec2d905551cb63c387648e130b6417846b18632288a340c7090686107a338c3e1089e210a31bc9f7058e223a315ccc11431189e1f0859f0acd165e4078a3a89bb3f1c1b087de88fb13845bc831b0d610e26417867117410e1624d83aa82b7056c8e7435589c22562191c0850102091a04ec58d120a311c04e823b03b62dcc4e483ef065d0c863ae807700a20ed214ec75d0769046604e811880330064015834507650a46065854c84f70c843af42778026019a136c0510689089674289f0836f0fb465d413d893e10540bb810d1bb9004e201822500263ea409e8013212e100a09ec1b700260894201813d0a721b7c3ca906101160454482800506a904f6112813d036e344c39e8c71131106de2018225093e004c08a8175199a2afc1f787a30842112c1868ff1036d06b60e288ca827b42dc2dd85b70b2e20b2009c403044a004c09e856d0af6373209ec403044a004c0518541027a16cc27081ad11be08f47838e8f001106b6051821d02b214ac23e835702be189c0a58dcc82bf0dac3b8414b989a1b0c643413d8146127c0bb919b18f1004e2018225002604c44238da0826314e484140138262004c6d081b70b66052c09e86fd216e09dc1c4413d8d9204f46de414b98e216ea0a3cb870199004e00981318596415468940138806089429c81310196057c04f82f3028e155c201849f0a72004c27085170a1a07d40188215068a0eaa0a3c40305e205f4172815908f2287c13d88a30296237c0938de51a1e339c69c8c4d028e18dc0d64131880608940af84e10ea6255c171809f0a72418424f85b305e232cc2a185170d02338c098826d03ea00b401890bf068a31d421d426d8c563202098c38518422a84629847702d604c20afc15f154e16d437e86c9052209b446542919b7a27cc162829084db138440381c704d9057e5538d4702bd027e089809e844b01bc0de8403044a112c14e832309ba100c82e9097157d13762ae85b70dfa094c7568bf4864708945a8829d00de06f426e83230aba16dc37e81e50be50c8e6d5872c853b0894225806f037a100c49485b70dfa1b24275830d178a1374112832307ae1d12112c06f037a13742dd86fd0d9213ac112830d0806138414e422580de06f427085bb0dfa08942ae86c91b7a280a41bc0311c9d13966de89f289bb100c27084dd00de20c46bd827909ca0bcc6ee8c4689bb20dc13c82f30596415426e483789c220c60eb806e905b2a4422f845515021e5c54d44038806208a414c2c710751d4620289f888071d4420184048f630b1c43c475193f2100e42090b70e06100c2a091bb12ca223420187418a820d2239ed0b70dfa1b2416289f3099e36f44fa859117751cb682e82250b2e2a42201c403058e1bcc0de89291a95100e39686f3037a100a396c8550b2e1bcc0de8d4a8e3b079c529440986361022379c06f10451b5e47689611b4a290a358c31717011a5e40d8c4f06e517d619b873c8bc312542fa434d8b3e0d3226fc2010bc106ee26f81ba8d2b10944a543ed87da1ac2207c111081d196e2e28d348bc30eec2f0460182ee05ec07c8ddc8bab0f5c56e4323864628b2201c4030b6e1bf436485839b7a46ea201c5970d2d0d4e1a989ee866b0b1c41642919eda2712037c29100be01bc2018335162e24640e38b230dae425c581433580de0cd426ecae709c62bd2202c2c711210cd6037805f162d01be148806f043a0b9402f90b70dfa1b2420183350baa13741eb840489bb42dc37e86c9122a18042c184dc8c032b8c85b86fd0d920f4c48a8ad1038e45bc27545f387ae2bc22eacadd07ae2c4a2c1d0b70dfa16440f289091ca62bba297cc4d1b6e080c6b1440385220ea41488403058e20b443f83d3038e21f47b685171111100e2018290880b101426ec1c7099736f45704405a16e1bec8288591125e1d042ea90e50e5a42d20f2c6c903c9100e02f8353858e221a148c29113f10b264d182f285230a44164806e866b01bc13c8b8905e50b2685b86fb20a21bf486886c90b2208744f98dbd06a60b244748a2d037e42d48ae90e509560cd2164c6c913e63e9426782c886a742dc381853b069309e433d4335895a09ac445432389c628e2164d0d10a5d0aa613c90f88523017c4f7406f9a260b24037829106460b144bd8841058a0cd41e982a9119d0cd642082c5216e1bf436481c709d60c5c154897886470a4403790b70dfa1b24164832306920cd4474434990820d241e982a911cd0d2685b86fd0d920cd66e089f2864725741e9895b10820aa62388404852342dc37e82c905520b1414882c5216e1bf436481c709d625f418d897a85531644191833511d20aa44754335a16e1bf43648def13d20c6c4f3432994560c6c51b43238b222574154895e8593017c4c1805f1cd101be465806f1a250ac616289f880df017c71f859100de0b147e289f280df25ec02f806f1082045448282b10262) (q (ReplayFast.packedGroup 6 0x5c0b88f3b03020a8c23680430252398c02d8fdd007a112c0828d750686202456385f90bf64484322817f00a642c425b80b518d60e4c0768f65023a01ec2d1819d1fc20e8c2af419d8cee0bec4d9837f063e0c742ed84cf07c6424c1468da882ff3f740b38ed282e305440948e630546016c7ee815902e21e047694171868605640218d7502d605c47b2825500f605fc568812901c2010c731803d101206742fc82e507a21a3412f82851fa9095612a86f48547054400b84770252131a0d2c4c51fc9016e02d815185463f8c7ef835f02a22b1a02dc05b002e0a8c7be8f3b0252398c23b8fdf0cbe10c47f281a510060c0c1808f5918a6065425e830587923f9a0d2c4770a3614442a28fe680b704a4731801705463df406c8f3b08ee112c7ef805b061a04146b98d7517560cfc17b83011fc201fc1df881d0cbe10c4219842d0a3633cc20586a10d6a12242de8fad060a00ec4e782870bf217ec2b390fd0cee069410985df09a203cc23f838285473f7c21284470252398c1838f7c802f111c00b83930545005e20b8fdd06860ff40948e63007a20242fd8645002e3f7a1a1c3650252398a151cfdf082e3f741fe804306b20be408a8129096e398c769803d10120e6487f85fa81f3035c151808e811b0e64328404383c6355c212808d1fba010c73188090bf243f42a38fde80873f7c0468fdd01ca3b4c0218399084a151c341923722c203e2046c3431fc60234263ce63065b0cb47be408d9fbe0db4046432d865a3f7a223c3431fc510ae6b98d750ba105762638fe282a310ac79d40f981ca3b4c7be87731e1e033c05f808f01f205640ae847902a23d921a1c4c71ef903e606780bf0ee6023c3ce80f882cf059c3c0432d884a0c1e32f8f3a83c708cc7f2418b86be3f7a07ccf0f01f23f82046cfe701d23f541dd8f7d01ca3b4c03c808d0c0a30747ed867722c2062c1198fe503c63f843ce84791a21078e0748fd51efa03947698079019e35cc6ba81e31fa6093487b81811e7508ce2628f7c83c7130c18385052195062e0608393072e43cc7f0408d80a2062c1c983971fc20c040468341082e3c3a0c5c77302523c3a046c18b011a13cc7d640f982b205747b280f9192d062e1a1873907261dcc787414181463eca07bc58b219d02b662e86e10065026e47b82c71071021622787e0800b172429f80ad000a13cc11b83b4800b02b48f086530d8a1b942e2857f0af615cc2be853f0aaa0cb44308447000a092c3488ec503dd00168f0860b010a17141c98005013608cc04586230c260ee4071824f03de1f0c30b862905fa154c0c58d94815b15ec65185c50ca614fc0a08249015a078c0028bad01161a4416580f71be105062e4853f09e60ed404d865322b61a1429f85f105e605042f280610c1d0506329915b0a7e1a1404d821d0be20bcc2e484f307561acc30781410c25183e2bf85730eba0acc289851d0a3e019c2a2838f1be1050630781410c2e182c1dd91628d67243403081ee8be3172427983ab0d6617c22f2c5e50bd51ace2e290628d0b14fc2e484f30b8a032c342802f042a0eaa342c53f0b9213cc1d9865304ce1a148ad882305e60b640fc85130a3a3b1a342c4f30b9214fc1da4653923e194c24f858b014614fc20c8c0901f2027c6458a6f09ed194e0438008842313a434282108c1b33d43ec459b8b3643722aac58b09ee171c2c345438b421664555448989e60cfa0aac4890edd02a6054815484b71f0c040825a87bb11e425a43cf8ebe25b21e0c3c1102507566e781d487830f0440590a912d90f064a6880b138107e600f802f005600c42e280ab07de07e41ee854f03ea182c1e7808b0c461a4416e89a30436377403f861305ca201472590c3043a07bc3e186292256459c1e0912e87bb07e400f83ef005e00c42a18da707b9150e00f83ef03dd0f3e00f802f00620f3a1eec08b079f0c2c35d41f9803e0fbc0fc85c503de369c3598c1920c6022a0fcc3cf003e0fbc01883dd19ca14540fc860b14c2241c0f38acc87df1d7403b80c1134620321eec51b15a50f3e1e789e519c616cc0cc8ebc879f2b44033866315a90d562e185a50a4900de1b0803684cf074c0e88032806f00dc03541d9849e07f43fd41a186b2183432986090cfa453c17c86db07ba0c7c27c854f1b2503560d080d503fa3b0a0b9c355124628140e189948263111422083f1079d04665b6819b117902764d589371469003e13b85ad026209dc13384e1001e0274037400f8262045413384e102e6112c2dd86fd0d92003c08c830d03b1046624e842107de05d2007c131022a09dc133811909c205cc22585bb0dfa1b243818727093a032c66687370116150c0ec830d0842423c00745438a7612742c685550cf6249a0b9c51702e5099e27081d700de02820ecc4eb1f4a06f44f9806f036f0afc0e3892482631fbc0988855191e14e424e84e11b8a09dc2a181b70dbe214c28b808b00121d840ec80f504ce0a9c3484853a14a00144824543806207cc42982150a86143242ac539093a1634270857d0b0a42446e28277195e07cc42a88579eaa143242ac539212212746e28caf10a7002486d81d70375213673d8e7f08f638f2422c3cb002621147908bf0904f14f471743dd86b20f720d7c827035d211e23a8b8c908b3c844324843817e0a1241fc8fb123120ee25a85450e96) (ReplayFast.packedGroup 6 0x25c34b415187d20ccc3cb90971f2a118c1888a6b1c3e0c7c2138373024e06d42208c8305e2019c1ca8150863f44f47114311a12e118c3cb83110de60c7c12a8636863f425c411431186220cc41f483330b1a1be42d39097084e0cc418ec63704ee0d4a188c4630f2e109c2e486e30b8a43040458e4305c50c1e80481da860b09e4295430389ba0d943ef42fd82ba208a17dc255104505be0b789be85f33ffc80982e91f1d0b4e26c9140859b194c41142c388d637e204bc09701ca128423183728547108c0288cde853345e434a8bfc835306a444a425585760952119c2350ac21022108c1c706360a6433386690ce60842029c23300a62902119c1c704650a3673383df08890a2e305827580960fba12fc38b0c8d095617785c2833b1f0c179411791be11540ce40a589360fb41ff83370a7a045c1d780a4833b117c563819d1b1a09520cec45f158e067413b844b17d62a5452085b7058a0b1c37e89b5117646c424e8799022a1f4c7d483df17c205d482b8bae8467070c4da419d889608cc15a825f04aa12740ce879884bf045412ac455165108ce22a89eb057e2aca0fec1fd1f75056e0ad827483db0adc07a41e3893e05d420a875d108e2d72068c18301a107062ba81c083bb165422e410f92e6043a0eaca970d55050e2b586c50b8e17245b981d5047640040c985c50d46076c0a18732838b114433f41c18ada10420dcc2bf0c6106962e281f917c9062e13c899109921d74546416982d2062a0d1c5bb1452397c74c419d8eca05d2087c49b021d066e2e08e6c83171f8c36486e90d8e41446a78e8d0fda0b4c2a8417f96aa017a0b8c3930de505b67198ecf171505a63c98d050fc5059e3d089a10489057628d877682ab452435e8ee882a32d2416188b4828700147d341419d4a39d208fce8d0d7a1df208ec80711c223240e4890282173e644a789c303862962084c3c11aa103e60cd817281e7127c2a0814081db2a3c1eb8aa881af194c44640b9892e14f42e28cbc816b3fac4f940a5876a02947948384814f165432b8375210102360f3801080f3164c203850080a723b40e2896080870a0c17a40178b26150a008cf7d098a05747f280a70022014c40e875d1da5004600b8f0f1fca0044731803901b201ac2fc80b900a63b4c02181950119010e0408043060a0332008c011014e010c7fa401180223f847ef83bf05fa02d47ee80790d36035c1a880e10622153c27c854a81af02d4341807980223f8491b8078816b3f7c0088fe1002e02d478740a79fbe00447f080171e1e0d5c1b580a7016b109423080b51e75029e7ee80111fc20dc473188090bf219dc03cc3dd06fd00fe69784b48023005c7878f7d002200fc769401180f23df400883c5034900467be80111fba005c78780a7084a3f7c79d83bb06b21d8c05ad0750f15029e0538e631036078c00b81ed02ea12641c640a780223f740f18f7d002e3c3c40485f9017207b4046c37b1ec902261ac83bb059a10c4316868b0ec5004600b8f0f011200447694089888e0dac02b80430742029c0dc83011aea0d0428381a280f30e941d1842a802305a40084053802e3c3c01fc163002100de1aa852a8023005c787808d002203e400b8f0f007e00dc7f1818b00a6398c05a87bf0d860e4c2fd821d0c3a042c1fe807909e6077203cc21d00860a0c08e4053802200dc7f18079002e3c3c01f805307260224085861b0172035c2608fe481af0c0400b8f0f02aa047a044c05307260044028807906020ff41b7834080a7004401b8fe300f2062c06b80171e1e00fc04786090c3e042c1fe844d06de014c5634079806e3f8c00880d7002e3c3c01f80431fc20e5c04786090c3e042c03c8e6301120d5c7fa4089802e3c3c01f8fe31fc211343a38fde80f30da405a403780f2398c06b80171e1e00fc0448fdf103a00dc07686c280f3112c008830d002e3c3c1b68f7d1e763f7c03c8fe101e6021c07c80d7098a3f941e281ed1eca04241e9820e8213005c787803f0086023c0a18d191fb501e61dd80d7007e01e41cb82fd011e1c4430486050c3e44d42f1867702121e2c1458381085a10cc26a85668023005c787803f00863f743c0870b1cc6182430f801106c63f8c0a88a9302120a5c7d640119fba1c2c304861f002e3c3c01f8011080205440848fdf0e16182433e914f0c0a0e6403c82f90a8e1b6c18f85db0b3e07041458d0282a3005c787808d81de3cea008c70b0c12187c06b803f011a004408540f9888e3f7c2a780171e1e00fc1dd81511fba0e641ac80f882a30544021836d1fe9054600b8f0f007e398c3c08fdd103a1efc05a85f907260e5c05c8fe101e608cc7f281ed023f1fd47b2847907ce3df208ece631f5a3f547b5918281e70dac1968e6308ce014e6678ed301e60c047ef83bb084a01441a08393002e3c3c7be8f3b0ee60604029860481e70c042128fdf002e3c3c1ab835f103a3f8c028866f08ce0d047698f7d07261dcc79d8609226a1e2a076c5fb0c3a24fa068c0df085d02d63df80d11201016e1898596802f005c2234053a1fa44841a78011023d005e7ef801706d63cec7be81291cc6197c2188fe50776038400b846b00863f7401e880905f21db42fc85fb2242059c76980531eca05ac0b681ed2162055c25b40538cbe10b4219807b01e619042ef828d09a617f200bcf7d02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x41e40f98033023e04ac114815500aa052c1b9830b007e30fa0aac3571eb5047e2b485710559024e094875d0cb901560498055184e0e92049cad5158a047c5648a29074a024c791815504aa112c3a9818682ab279451481551596047c15f81ef0515024e0498515074905560aa809381262b3208fc3d1074a162450f8f2280ab0f441d28589023e145456889e5058e01542e28a1f0dea125c1eb88a480ab27941d2811f1e3e0aec2888acb120e0c4416382c5038e1d6c2d285890e9612d46ec8fc11b3e35ec41b81af07f626340ed8e7f00aa1b0c77341ef81e62cda0aac5110749047e0499037023e2b2c0498a7d02aa024c45383a50eb6024c5cd83a50b120f4450f8b91094e2e0412a844b03de12d415d91bd1bb20b2c4b4847d0c19055618883a4823f0e9428d8155023e07be04988a7074a0aec1e88589143e20ea0aac3a50eb6047e81b80939e46047c0498a2902aa1f7478f415585720e9208fc4f9145214943298186812713e40498545023e09d40f7411f87a20e9477783d1023e024c56a8155090a083c5bd8b7714222dd426884a707c61a1c746428b966e2cc438c8b2a82ab0f443bc83a4823f2b541e883a50b1229fc1ed8a790e32287c53d409395aa0f441d28779023e29ec25383a507a228a43bc811f14f62b5414584f90a362b2c26681fb0b323b5c45c8379012625a453c411f95aa0a2c1d28a29120e146c56583d10ef2079c4fe8155023e09e42538b3085170e9427c8a29120e146c56583d103f61de453f8b9303ce0a2c21b8b8307c61f6c4f943db9452194c0798aca87a328a41d285c70b9e292c2a08186874b0e941e88f22874b2b4c1d2827700e61bf43648a21173e32446de43d187a20e94569827700e61bf43648acf0b22434451484390ece28421e8c3a515a62b3c26785910f490e967918a291596194c78f80d1030d018e1f184a700c6472a1c1ce21044738ec27182218442279a059c723044602cc76d438187b23c8a1bdc44b024e107c46f433d8a623682189c23b00dd0b368ab89f4845f12541f590c318be08bc42c85e085230fac2c58a1f09ea42920d2c0f523720692143c18f0701081e096878683d3034417e41d980e621720e2c9df03ce23da068c27921f203420bfc7b113c105963ae8990827339042a640d18a7e09e42ad850f05220b8c63c4079899a0a6c03980790dfe43947b690550e06076433a917b0f220eec07183828157060c12880d10c760dea021c513008604e40b280ab00e61c1432982c50d9e3a644bf86931a250596055851300e61c140b28ac315ae2b643498ae682cb01cc37e80ab0a2646ac1eb850f15e22bfc83e8ad0827302ac28980730dfa46ac38288811e462ca4760869316fd02ae09c884102ca144c055849b0a1e061a0b2c0730dfa46c44b987b50f8e1ee43d58817095e1f5a055c4d702fe074409c81bd008616b403986fd0cca203c0e2857f0b8a02ac03987030c9e0cd410381e100e61bec1638883110a175c44841398b66144c09c81990ca6135c0bf816500d313cc03441c589ae162c2d6833d021e161a0b2c7a90f560f543e54139808601cc26b817f0b5a1bec82887a3058a0ac44bf859b1a25043e2c282871bfa108203ec2b50141010e2898165222e135c02180730df641444b9849b0a7a0cdc14e85311c4e3e04329810f000a17d469f812b0ba628fc25a8721203e39fc1b28a20808f0b3405040438a2616cc26b80470a1e01f409c804305e904e628985b308ee143c03e8139020a27d450a83d9038a284a03ec2b5008f011c289850f0142194c4fa83d91125011e18980730dfa46ac03e804702cb143c4fa40478e0a1a6437d90510dfa46ac0f4919f1c720f5c1738a23008e059468441e987ae289203eca49147a28c483e81e880e701f421383a5056a16ec22585b70b26163c85b85b317be2f646e88e230e520fc41f981eb0b7233ec0f9907100e60f6a1dfc3f31bf10e9685b8d1c8747479c40643a18a7a1d5207ec58b01f901ee03d87e881e301ec078418980f606221cbc07b19410e2e03d8618808b01ec022438580f61dd21c1c07b1acd0e0603d922286ff01ec308437b80f618ca1b6c07b0d190d5603d9150869f01ec86343438792002a108c31b038e08442b1856509d23b3c2044341825610f2199c523010a1492021c52b01d23fd431781b100850cb65e18bb119fe2ea218fc621062e1ac2188c47304a90b4e15889ec85833c4c4f6408d953a2ffc046894885630b144c0419b833639ca113c05f1c4a10340bf42238e46088c1138fb484bf06d462c422fa186317c12f4169904e017a042c47504a901fe03d816880fb045c2dd407b8f8a1f5403d807f00fa14ca03dc07b0e9e1da203dc22f0f9e1edc12a847308ea1d6c03d86b90d521a943d787b30f4e0f8c2528fd7010a1ef428887c080f701ec03f8c6320921ffa117c7cf0ed208bc2c48a1f0e49088615f8aae83470ac416081a300de087427081d6834742dc37d9051058a068c6dc89ec83470b140d187ef0441068e10e82b1058a42dc37e8e9908b61b240d182d3044327d411089f285a7238c6d2851713e10546213909702a106d68fa824a82a32284201889a812f118c3cb842707d2425c19983110dc629ac70f85cf063e05441918097096620b441185cf036a1e141648f3c836b092c16484b6812f173c16988370496) (ReplayFast.packedGroup 6 0x162c00981fb0a2e07d40cf83570b9a03744e785fb0c7a38641b583b501ce0a0c10e815f039e0b1c87288c0801b001c0fd8517008209642c4858d122a272c0068abf0d3d00362c680410b1616242e5893b11ee25344a2895101360f841628fb711ba24c4051823c800f001c035858b0666155c00682b51bb5003603580070b160ccc2ab8ddb0082001c2c481d500d600342e6858b066601ec2c68aa5089600840eb827d0aae0d5c2e582eb025601f400985b500de1bf438291ab23621a646b4810b013a051c451884080fb162c0eb8589078203e46a28d55053e332203dc58b066600840eb85570082386408f8efa801b001c03580410b160dc4199802103ae019403d858b00d6001c199802103ae0dc40208589024e0034069810b023e0f040c28d3880f7162c2c681091ba6004c73e4065856a374c08f8d50800f01ac2b685690ae2001c03d850d055e010417883430ada15a42b8856f00fa375c4e9865b00c901ee020800700d60bc42b685690a1a0d0c6928c391b96335c1398dd6800f001c0be806b05d613e4020800d012a03c41ab83731bca01ec6128d2d1a62037433c407b80f631146588ce11afa378c14f80bc80f703841dd811300f635e43b68c2c822730f43b68dde80f70eec070825700f60e2c2fc868b0db60d4464d8c4081e30d5c2c4858d154a313469c8d851bd2380c06e825707760e2c1b6868b0bf20d9a006c06b05d62eb41b88127001a03666738d391b0a37a47018cb9053e038412b83bb01e1003602085890b1a15bc1bd8a62800f01ac17582b5008215b42b485710ade001c1b88c65024e14341e383c90cb610a40328d3d1b1237b470a8ceb04ae0032003c06b056a145c02082590b1602540038abf002616d437e91ab01b2304408e90e505990366009858d0ada15a428684f90b1615c42b783b7078e0f2432d80650f3e34f46288e05161e2f5406c876d2395001e2b68569012a14342c6806b056a145c02082590b1616240038c0d15462fbc5e983e102260f2460784a90bb245d414f8d88822716242c58a5718223f2a003c06b05d60ad41ab80410b1615b42b485710b1215bc2868007078230441db83c70792196c0328d3d1b1231446f681830311001e2b685690a1a025403582eb056a145c02082590ae216242b78299022620d42a8830d0dd21b9c1b986c920a237946de8121078e0f2432d8007182504862c48c1106fa306a089c58d00d60bac02085cd0b12172c5fc89f5182a2f74315830d10c60b1c1b983ab118a37941e3837c812b145c02082590b1616242c6844b023e2e941b9830d106a39f44fd408f8a1a0cca035c08f0b120d5c2e6858b0b1a172c0908523050a142c0898d6904ca02541c1806a822716242c585230b960284668823d03e6087461180410b1a06f408f8249022605c455281c3035e31da0e1c29b217204ac6558d29187a02f466d41af98721fcc6e341719bd21cec6e94113808208740de85890596044c0b888a0824717342c4858d0b960e4c09141718b9a16242c685cb02e21bcc091c3b5154a321c0818c4c82271734089817a82430084050408f811e00842c4858b0a4641dc2b685690a921432047c08f04fe15a42b891e70565047e2c585890b1a016c4e58f3f038e39f45f740f98b1616240eb83c1021230a468b812b023d01f62e6856f05e2065c0c98dd7091e0192035c589236901962c585891089010603280f9008201f42b48571055e0bac75d406580fa03e4020856f1ba201940358121056a30e2090c5cd0b1616245d68371060a14ac3ae83c1100220c2035c0f9008215bc15a82c31aa218bc61c4065808203e42c585890ade019403582b5058604bc6a8830523b101ae03580f900820ad4692406b81f2010403582b519ad01ae06c803b061e128c07c8041053610942c585710b12060409190730bfe01ac1ab83050782042c7308c9e8213162c2c481d7021103e607c812100f904de2e685cb064104862c585890ade16ac295411d8b16004c84540f980fa15b401085170aae03e4793409d8b9a162c2c6809d023a2f2c6378ccb0bce346a08ec58b137503e602080550b16075c2c4858d03ea282400e8031068a0c0c1e080131306243c0e189ee808303e402082dc81f3162402080cf857a370c2c5838f04ee1b52047c08f0b120af42c581d71aa205cc08e82e102160b3c6e140418082023e68f884280830a6c03e84250b1615bc09080210f92477c0eb827f202e319406785ab00aa04dc60b8c29184a307c02080f903020f4c619808e826f048401090170f9231942b7807d0b5604dc02a91df053617340d783691a7204ac0bd883c835f15bc03e85ab00aa162c0eb91df084a16340d78c6919920da41b286b71ac63564312812b067e458464c83930ee506be2b790170f92162c2b480f90e9a0df40958444826f01542248c38824315bc1618f5a80fb162c2c4852300fa162c2b485890ade149c1b8844480fb162c2c485270b16008403e81d7026e162423581af078204820d7c0210026162c71f407d826e01f4010858b0b12075c15e908d002235440ff88cc826f01f40108571196e208415a90ea80fb04dc03e846b0297162c2c48526826f15a42b781f701d20074241807680fb008403e81fa823f332405e8c9880fb01f409b4113822604340108c2302b217342b485cb0ade087477a8cd120ee)) (q (ReplayFast.packedGroup 6 0x190c49d40538b1616342ca85b50dfa1b2485a893d0e36253a01ec18f086200842a780071b5e31146be8035077a093c100834e807730fc01080070b96156c2c58589007600f402c850b1aee091402983c102161e7c2188daf04063112029cd650862356a01ec0070b96153c2e6858b0b12163401e852706ae0124029893b11ee2c6c2cf84cd0c8624c44a882950da6247427f834d086236ec6b2824f039208b2029c03d0092163447e85b50e0619d40298939127a13343cf843109fd014e01e88fd0092058402986f3000e23f42da86fd2356172c2ad85cd0b12068c40f907b061a04e40ab4053800e16240d1881f004a438c49940498b161624024403d800e172c2ad858b0b12145c2858055007a01264a690e3129d00f62c4858d007a24ec3388950807b15a42b8858d04ee0acc16590c5127a07744a9403b8042001c2e5855b0b1616242c6803b0a2e142c02a80591282251449a8943128e0c6466c403b8b1230fc003858b0b1a00ec4a0894511da24d447e82c718b620cc49582c5004a235201dc0070b12162c2938c3f0b9601646bb824500760dac01e8c291aca35346a48d5b1ab203740c783bd1816453c2a3403d8b16014a01dc0070a5d00d600380dd01c630d2011c4510029008601080070b16162413884f9004600d401d8c351b2235bc06e806b0e8500ee01a802304e20084024803b007901ae88685f900f601c201dc0dd02aa01542e580070b16075c695819f003a091c41b8d7b09f201c42fc910d1d8600ea01ec0230b96001c2c5804903ae34ac0cf82470b1200d413884f9004230b4761864b0a561a2c1ab807c806b008c13884f90042162c2c48059006a00f4618852b00d6311407183bb0db6453c6058c1f00db0604612406b98820dac79c8c4c807b172c003858b03ae34ac00e8247106e35ec2c480dd040214ac01dc35709f200ec6bc88090bf243f436d8d7c8077162c2c680af026a35f46c080a32322046c345803b193900d601185cb000e162c010805903ae34ac00e8247106e35ec13884f90b12163461a80dd0a560d5c01a8dad1b5e02bc09a8db30146464408d868b194a00ee30190ec806b13e400386791b5d008e003858b0076075c0d591e9043a30ac02e8023186a31cc01e8dac8047008c01d81ab185601742c581d7043a47a40108035040231b46bc803d87320d940814035807647a407181ab1856017401a858b03ae08742c4806a804700ec8f481ab1856017401a858b03ae087413880210b1200f4071802300d7305c6208a9f07320684622402389f2008c6bc84df1be5008e27c80230bf217ec87e91610db62a7c63f403d800e30d46398dad02a6008a01dc007009235340108d6f186a00ec06e858900b2245413884f90b161634295803d06ae0874543806d039a17e42fd90fd0c7a072c1e18289127636bc3c486db0426168c1f082ff1da901262c4802100b209c427c80070b16172c024806b185a3b44325852b007a1a2c1ab824b00fb31143f286db0d3901ae13885890042016402484f9000e162c2e580dd00d614ac01e8357049635f454385f921fa464436d8d81015e35e2035c27100420164024803b09f23b4488685f902aa06ca024c4f90042012202cc05900d630a41008d4480d7080c31a4059800e30d46a681ff1add00f613884f90b16162429583570042001c48a803d186a35346b780dd00da0f0c1e0403d89f200f4024cc291a8a137c6ad403d81c6162c2c483c10216415485a8251077a06440228c2d00760e5a010c58b0b12148c02c8155007a01ac024802080f70d5c29540498a1601542c4858b03ae13e41b58d691c32080c01d83c1009238242288788809316345e388ea8043162c01e81d700d6142c01084f90b16162429583571c1237ec6b486db0c0e012201ec03d00b3142c62a403d807a142c704403d8a16087403584f90b161624295835700b237ec01e86db0d061a2c8b08603153e012464681a91ad1016600385cb00b2092c0578d691c2200ec0248607232101ae003850b1b7d016602e82648093080c0634041800e36bc6f18d310d9631fa010c05918820124614400d92760c6c4984007801a001c2c585890aae14aa006c0070b161624293856d0ad21434003858b0b1214ac010800d01d204dc504827f10620ad4084400d801a001c02a80410b121634035836908ee380a035c00700cb0d8402a4059807a00ec6ac400d800e162402a80410b1a31141af84771899001e7a480410b1616242c6806b000e003415a82f11a4a0b2c417810500b201ec032806f0a6d019615a8357072601941b8836b01c2372c61c870d1b8d01ee006806b056a001c178882f00b2354416c8d2506ae01042e685cb00f601bc032811f03460dc41b584c502460eac6eb83c513b501ee006806b056a001c2c5810900420ccc2858dda80b30164132400d800e078402082590b1616242c687a113421d64006807b00fa025451d8a4713e6016c1f08f5f145e026c1e089c70b1218da04dc231040902560e38d6880fb16242c5800703f6145c03d8c0d0b16172c2c48a57058a0b1c4e088bf047a028c1eb8bbc80f7003412c800703c201042c68abf022e16d4381864f040a1bf48d5806b0b16004c0fd851700f627d45f68bd1052e3b0203dc00d04b2001c0f08041157e172c3ac81170b6a1c0c3278205041200ec03589a100de) (q (ReplayFast.packedGroup 6 0x14c00c84f300b101ae00085d080d301548c782c707b22ac202cc05500b2119c21d40598052015402c84b510320f640f8405980aa0ebc1a085dc80af006402980570d9a01a202bc057093a014c00c81151b9e05d462f82910151015e02b801880a7006402f805300af194c014833c80a701541ec80291119010624b80068053006401485b303322102014c1e9003309dc71080190052004c6f340198052015400c804100260b1c1e988ac80830154014801908be004c74390a30df641442a082c710ee010400387d907b20b2c63c88bc80830004718401980262c5c02a845f21461bec82880190fd500a600989ee8033000429d8db9143e001e16080070052003e1e98054800f010456d800f000e006401482bb237a078c09e863902d63022025c43d00a90106014800f0a360954003801905761f7428a81fb03ae02343a2804103c625a409485ee80830ac45134019800e003c01482c10092010407b8adb001e00a402084e100aa0f5400c4041805201540258041001e001c160804909f214944b483d3144d012e007800700520b04024804109f214944b48b0515b6012c57584370561012e00782c1008200a402a816d0eb62bda020c00f00821454583404180822c2a024c2b704aa07b4025876105e101060228029801e014c36c800f00a61484020846904aa2da40248b65161e001c53a8057043a01640358b67005201fa035c519001d0166007805308d20954020852116d20f5c5a04057801e014c23482551325014e007851f00a62c3c020800f010a14845ac851912422da425487d116cd014e020800f010a2d92024c51f001d01161ec8054801f01040078ab480830afc4f6400f961a2c3c0208013001e01e45858b0d0082004c1548044801f015c0248b0d0082004c03986fd0d92001c029806f037a36f46038c03176a003c0f28bce80a7014c5868041002601cc37e90d10d922c3c2c8800708722c2202bc05300922c34020801305522932029cb0d0082011600980730dfa1b243a28dbd137a1392020cb0505a6001c3298041008a24b2024cb0d0cc62c3a020cb0d161e0104003865301a201145da81a711522eca022c3d700830344585403b84b209ba01ac3d500a9008e18c805480332c1428d8b0a802b144c02a4007910a0b1c4f64001802a112c0008019000e162c2b685690b12172c2b78035024e156c29184450a1a047c03080d2802b000401d8e188003006401a8001025a049c00a836f0852008c0228ce71bee38540778088804730fc00ac019006a172c00a858b03ae013c6158127000e06d40728d9f00c200042b485710f860acc02c4015806a00640968041004600540828f3f01a5008e01180410e6204140008019000e162c2c485cb1ac60dbc7018df70782092c0728d3919ce060407780891c2a1f0c06c850b1abd010601a8041008b00640968052808300d400c85690ade112c0938445023e3262000c019000e172c02082190001010677e8018800300643ae8019006a049c0968055004617342c4858d02f6010400080451a2e31a46b18163113a0052022c0230b1616241e04001800e3264652822b0001010602a85690b1216342b789af079e32e42278445136d008e02283c900820114024810500ae016401a82b5003201d409684a3216a0f242c687c3019a0654625814500d6008c57a406b800e37a46db82e91a71016600c8075006a04b4003858917323d5c0ce40578092015402b80350032001c2c58589025a36dc293875d1dfa13e42858c871ac603546c2405788ae0052024c03b006a012465c8045094616342b4856f216a11145e6403b807600d2029c127197101260938018808b00d43fc803b825a006201ac03500320dc484f40359b96015401a83591b8d00d600c85cd0b1616342e58051067e0d14180875d076100861b18054803300ec01a819705c615bc01082c30031008601080070b96156c01d8343006b001c01a85690ae2162417982b3019d01062e6856b0106021c061813e806b00641ab803b094600842a780070b1616342e5855b0a2e13f40fb81fb1aee091400e8031006a30a46a68d5b01ba35246a883bb049a0a9c6648d55031a302c1bf917107260d1c82f40358b1616241e090b50215006600c805506d2006402a835f1889006600c8c4500aa00d41ac8c40806b006460f814b0b16163419f8019006a01043808007004201642858124806b13e42c5858d000e30d401085cb00ae02bc2ad83451892142c01a83b9106e30b4614806d008901062c6858b067e0e4c00c8701182e001c61a80210a9e172c614824b0122093c1268c2d0f3630c201ec36500a9006602a801906ca01542c5858d067e00f200cc05500320d9401e80548033019470180071b5e16342c585cb0b9a006401085890ab611dc2128ce100820ec46ff805707720d1401882d51afa0e140c08d308083163401080070b96156c6d780550076162c18080af10063f3463f8cb11ede34c407587c302c6080c020403b807633ac2628cc4807b37cc1b08c4080770c3c61f8021000e172c2ad858b0076075c27e803d0092162458040498b162be402490c504ee01cc00385cb0e0619ec5fb40498ad215c416582b304ed00f600380210b96156c2c5803b03ae087427e8c3f0a9e16242c6803d18a236ec7028d89049e0d841dd820109be08b402984fb0092) (ReplayFast.packedGroup 6 0x25d2013cd131c1e213c0d3821e8037006c3a8806f002602d400d802f111a46ec0d3802719d100be4fa89f30ea2069c4f880278a260e0200dc07d056a006c2258117004e0fc46fc40278026006c0138e2500be074c01740278026006c031811708960efc013406388be015426d816903a200be22d8e98804f006c08b801308be0154289802700fa07dc838873d097616bc2bc82ae804f00b4045401b816a01f4009806700c60a4c017801b004e00b42e28499029a12c41fc80ad078a194c693808d097a366c176406380ce02d4009800700c6194c03880af0191018e00380730dfa46c48d580131d32344c62f805f0a7a018a033c0b5002601bc0338007018a02f40578d12817b151400380730df6414429f865300be01c406582590646099c17b80bc8197350c03940c58026144c02a800707b202d4038c0af164d019e05a801300de032c26b80430a2601c40c38499018a004c2d9853d0ca60c9c1528e2500cd032e0658da11a26383c0d3911d130d032e24c80c500e61bec82886fd21a2194c02f81d103a6099c62e80cb163e2c9c3dd8b1881970bdc03985450df6414405ec0bd01930f5c57340bd8b2212ac2c883d90d3e42d4871826b04ba12b481486ef06a902d603e801301a2057442040af80e61bec8288db880fb01f417e801280fb004c0508e971046194c6918653057e34da036c0c10745019e27785b30a5236c4861806d008500ee01d80b9002500ee24a85c500263e9c00985b300760a3c3ab8331067900ee009822f00bd004e01d801306a500ee0098e3f002602bc0338b1321ca00ec03e40af80262c5a03ec0130ba9019e05a8067055202ba033c53b0026019c13c807d000e0bcc58b82cb0e1d02d60098e3e815f004c710406f8026243c471833500de16cc0578199140102be4ff851d1229023e1eb891480df194c46540298a3a00a2009c27700e61bf436480af002602d4379401384ee01cc37e86c9011e02f424e806f002613941298105019209040bd4013837a032c493827700e61bf43648013011e461c7d2916f00a901be037857d090a023a064c06f011e0fa424e827700e61bf48d886c907d6001c1ef84e504a60afc08280cb156612940a4406f84ee02bc06686f3011e0454064808f015e0334379806f00e61bf43648c7b061a3e940db89f2819b01bc03986fd0d92023c0de84eb061a429441140c980e61bf436484eb061a023c6de806f09ca094c677889e80df01cc37e86c9011e02bc03781bd09d60c340648c7b09ca041412940c980e61bf436480af00de02d60de85828027033c06680128163003421b408f84ee02bc27080730dfa1b248d580c9016a034c11980b101f60a5c04789ea81a702d4067c0af044102d606480730dfa46ac36480cd04660c6c11a80fb0aba0a5c05a40cd815e01bc05780730dfa1b240de84ca819702bc03740c9819202bc56b40c98be602bc11182a9017902be06480cb01920334057827700e61bf436480ce8197032c066c0af04ee01cc38180bd0e8246ea064c277015e032403986fd0d92033406984812375034e05780c904ee01cc37e86c9017a1504270868f1b7a3a7c41440cf9b7a227a066c0af019209dc03986fd0d9224540e38dbd1185032e05781b9019102be05e80af0831013624f80a302f215040358b73009902be05e80c904ee01cc37e80a3020a094c0de80af00e9032613b80730e0602f42a089f301920d244f980bd0a8227d474f89f8819309dc03986fd0d9213940de90d113e602f42678fa5061a14d441140bd817a068c050801300e61bf43648d711b79031e24f806a817b02f44c340c3891a001a05ec0a1002601cc37e82c50d9206b427240a98192001a053c29b11322b9a047c5b302a20e0a045c29316c5016e77f886c804b0c5402a400d8b8a172400380a9001a009487c82f305ea45a48cd8cfb071a05d409384b8801b02a405780a3001a17ac05384c50c51003605480af0146171c2bd875d079a17240068175024e0bc416580850252311c08285730afa0c4c6ea8445162a2bcc19689cb0422016a006c0a9015e028c13c857b0b8e15f44e680bd0eba02143c783cd01160ad46a98d0d001a3722045cb730af615cc0fa919b01163a3c04740bd939a17142b9857d014e04bc31482b505760c4c0d28443079502be2e485c714d22dcc0bb40a98b9202a42e485c502b20b9487c82f322d226843008cfb014608dc1c680af0bd6179430986290c46459c89f8d6b042d02be2e482f321f20bd40938d3a815308ec0a18176814f171489e866c801b06f40378b15145e071c00640a5889e015204ec53900d5026e29d807c812b407c80d847b1ecd024621d837300a900060008fbe811b0004397408980020cea03fc0010e3d01f60008a1e80f7000485d407980021ff203ac0011b9901c600088fe80db0004245405980020cba02bc0010b0d014e029832b21a6014c2378255208a15f44e885411079014e3cb83f5000e44cc02c805700a50166899863680a744cc029831c80af029c5944053865643c44208471065643c402c849b08360fb40ef8e1f0a82014c1d58373042a049c06581eb00ae1f7416f405786660b7a029c001065611c470f849b0a820ecc192841b0b0a16042be857703e6215c1d5401980a60064027862f00ae01dc0368d9d104501b62d982c90579016619c80a48033)))) (q (q (ReplayFast.packedGroup 6 0xcfc12a82e300961d740948002800b00040428001000a014c28d918e80a70014039918f00b60014029800f1445014e000851500a6017c12a844b00c6001402f91fd00020aec0028255089641ec35386731bde003c3ee895c80e70004029805b000a017c12a844b11d223b447588f120f61a9c33980670a2a1c6c4794067808a2452029c00500b60c7c0804005800a01060378044800b00040378005001a010402489691b4101060008005013e46f4037849f005e25a44fa402f80020aec12a85c703f21d84029400d801a01d2002c001010a0014017805713dd00160228841005e001452a83910001001600080671082017c12a844b0a360014522886b14b629742af859f0952010405c86ad0d5246ac8d886c102b63422033c001005e016c51a851b008a28e2031ca4114a629644cb8062805f0004037807300460954225802f1082157c4f9914b016100be00082bb00de01cc011805f00820f74033802f203d019e000807304aa112c03780230082472c35086b50d4e19cc033805f07ba0aec28a84e100b61c041ce83a713221b5c25291cf027603ac7e080930e9901ce033800100b60aec3ee884880df0214000406780020214022800100b6017c12a844b148a28e41f080231ebe27ca031c4a901c5017e3ad800080b70c44000405380021bd48b48c8300a602c490d84b880b3408402a902880af1444000405383261e3200ac2630029010e28c80008033127400c403f800209543d6859d155a0344812403b8efe35747e7847b1ec500be25284a71491006617d80018156000400c804500c500060218053007e00ec00080c5005e01cc28980b5099e017a01fc043007e009c3c7808c807f025c00c8187008602c4703403b807600fc2a08096807f006403383d700c500ee02180c500b6034c05a82b5007e015c01d83df004e01bc077806680af039c021403f80860314058806f07ba376201dc01900b60ad406980010086031402c803b00de0f7418380671f82037c047403b8002016400c805b0116010c01d80870f9900ee000805900b6006415a80d30086031402b803f07920c1c7e180df011e00ea077c02f099e1242069c05b00320004289808a80b7010c24d805300b60cdc14e82b50095016e0218053003214aa000c09700860004294805301de016a05cc0d30869015e01380b8808701cc0468043020a016c04b841901dd010e021809700ae03c405a821100ce03cc01740f180b6194c077c3d700cd03b628180d91c9903ae4268065204e3da423d902281cf127404640c5a12e02341f485a708ca1112061c0c50185038e0698c3681c302f403540b98172030a06fc0b5038e01ca06ec02701721072037c4a7094a01ba02ac35900a903661af805481af0d7402a40d586d20152069c34b00a903462298054819f116402a40cd88f242fa003c48f000d032e249800681930e1c00340c587ee001a05ec499000d02e624a80068163171400340af89360e8202dc05b00c502b618b805481373e3c2e08f9e80fb246c0b940718a42016a02fc06700be1b7403e405b815600660008096802f005c28a8096802f005c28a8000802f1454055400184f2023417a853b000243e4179816701a2016c0068075067e026c00980550ab61fdc048825b08ee04ac212872d105647e43688749103203bc071824f0a5a0a1a009c0d10a7600640b24001805e004c000808c80271c1c00980bf0182205404640138a2e31e413c82f5056a0b2c06880b50a7602b471486d30cf61c5c00b891d015e02c4009809b000e04cc42880708027034405a82790a76362c1058661058e004a058c05700b702c404640138026016a05ac013162902be00981c4815b004c58d40ab802646d204bc0131315023600986368117004c1c4407d80262c02039c01313ed01c60098bc280df004c5fe406780262b92031c0131649017e0098a7280af004c57940438026245a01dc013126100be0098b2080530184103402787d6001a00dc0df015500663ae862f04bd00561308a7680270054009801b0032109c021401b802a00ec0098015003616cc14780070032004c00a801b044e01cc37e849d0df641448d8806f0052142401781d10ca6009c1f28377094a05240c383750d9a044413d8795081d00be6dc8d128053001c00c801500e61bf48d8806f0276473c013c42715f62bfc58181a715f9006e00d8015002608fc00d8013004e02e402f4027802a004c05c822e80371d4441280068033005403e801300de16cc00c833100a6017c0de801b004e034404b80710b62076437e86650752003424e810f0cd620b41cd880f00ad009e00980150032363400d8013002a0064037851d004d006e00980150a26006200ac01300360054009801b0a26004c03e802901a2035c02a83d315c500a6014801b002600561ec80148053004c00d850f1b41006e00d801300de00bc0318029163a2c6488e898480c700bc03380130ca633b2017c067003601f4009806f005e0344329888d00c646ea017c02903b21c0c33a802f0116261a017c02f163e4474591402f83b21c0c33a8aa7005e452453840678036004c037802900cd022e8a4897080cf0234033808a811b0234538406780ce2832046c1d90e0619d40459149141a2c7a045ca33163101c64fa89f307ae28ac033c1a70cb203b2031c1a70cb205fa017c9b9034e) (ReplayFast.packedGroup 6 0x7e00180f723c2130c157401d80060a6c7a28f1b1dbe30ec7c64007806e0224003801d009600dc044805b067e04e40c3401d806e0224003804b000600dc0448007013603d402d80f7025e031c0174007800603dc00382ad0afe0492003c007006e02243ae8129082a0032003c0370112061c0038103006e022409a8ff50042155c02c4007808200dc044875d000607040818ff500ee007402380f703ee0abc2dc801f026a03ec094805b0b9e05ec29280ff0a7615643248093000e025486d80b31021011e01b8089027213dc0d882830a7a086c01f4041806e02240018041008e01dc03081030555011e023803701120122020c05d009e0102023c003006e20dc07b8d9f0052022402d8052808300dc044804a8063011400780de805b02f403f400985f20154016400380c601040188003001a00dc02d8017008a013402b8047001202d401c8fb5057e09a2026c017030d002602680090ee20c04401404799ee075a020c043000500c601b803100b60012018c0030062018c02180370066038c00b844b00ae01140658023038e010201dc075014100c60018017018600dc0448044800700dc0448003006204e401b803b00b60cfa01dc03b009500c602381fb0021000e001800d093e00ec018400380ce003401d81fb01ea01d400880d3006e112c05a81411ed60444087852509e6079c00181371ffe035c7fe403b806e016c00680890252019409c875d082a0cfc00780d3007501963ae81fb00221054023c00f008a24545df81e7151500fe00780b3007d00ee053803a807f01144d3403ba022015480940398ef605ba01bc0fd015500c607a809c805b40447fe82e91f19009600d80db094a048a00dc01b01aa0364740400b801627e200dce8300ca40d2000c031008e03a40728001027202444d18039024e006c02380c10072049c04889a301ca02fc01680c501ba46a425e87f10076045c3d640218a9a156a000c091017e032401b804701ca03a40188039024e000402b801b84da00840858025019e3c9481c90071f363bac1dd816300350086010903500aa40ca000c03901f200dc0004021804203648184001818202fc0648131097a1eb4085813b019e410c26280008073011c072806d018202fc01c80ab01de12f401f4037805a02fc01b8069018a030425e814f015101a601b811501b900de0358115008e039401b80af00d100fe0818125007d01ae0238019084600dc27880e500d500ee39f80d90e6900de0608047003202fc06287e70062039400e80ed0dee03342a0839f006e1a040bd823903ae00ec03e80b68077075c3a6803a806f011c093803680d701b403540cd808e006405f802d019a039407481b502ee2102076c0470032106c2118577024e02aa048c0f7027d011e05f80c101da050c04880c5008e4492053c0a702422a3a0a1c0bf02860304076c4bd01b613140764143818a3c04048413f80de02aa076c0ed01aa019400040db81b63a4406c8e9281b70354032904280f313cc03c402f972a00bc401409b8a7214f429240258216008c0894015800a008c01280da8007000c00a400181360002076c0ed000104f60018c9280fb000c03e406d800601b2053c003014d04ee0018aac808f000c02341398a36000209bc19b000104d600190b28267000c8e6412d8006089208cc003023104ae001883e824b1bc4000412380061672090c0031131047e0018e84823b000c710411b80063a5a050c0030141045e00182d68227000c36a411180061afa087c003061104360018d1c8217000c4334109a05a0002082c0031845040e00191e68203334c00040fd85de000207dc003214d03e62df800081ef16a400040f18b4e0002077c5a5000103ae237800081cf000c55740e380062aca070c0031689037e0018b4681b7000c5a140d380060b72065c00316d9032600182da8187000c50540b980062dba05ac003050102b62e080008157170c000409f8006265204cc00310f5025e0018a5e811f000c4f1408d80062ada045c71d13b9022623a8000810b045400640738a3e0002037c2b90001018e001911e80b711cc000400b80062aec4f14007800e032c1e2800a80a71c04025404989e6012a01ccd83000100ce23680008027000c47c400d8006208a002ce3b0007000415d8003000a0cd400080130a360032009c001002602140198003066600e4029884b000900e601983330fba075a009c001010a00cc001800500b60b940e383330092153c03181d71af61c04009827918863c6c73b85f71ffa00e406d801080c7000400281c7010a01247dd8fbd00ca395c80682f4809300040428255061a02b4011804900c604a43ae8f751e163b345a58f3480c700f472b40538066062a024c00100660ccc04281d70026012a019c0330002146400183808083451483d403380021454001888c805f13b407e400d800601044464003800601bc0c38001010a000417a800d21b6027c3ad849f0006440c1418d9b1b0e315c74d8099021a022406681d7005e149425e81bb00660324061402f801a0bd42f68003800201bc001849f12d201248de809f005d000e00082f50ab2146c12a85bd00b601bc19f85150006012438480e100a6018c68380cd00be012a031cd210095017e3ae901480a7000417a827d237a01bc12a8cf9009604a46c74003800246f428d805b00de)) (q (ReplayFast.packedGroup 5 0x10c08f4009800e002400580430171002e0388009800e00c4007801701c1001e005800700120232003c00b000e003409c865300e600c2005c2bf0031001e00382c50031001e0038da10012006415f804500e6027a003c007001204e458b40079196002c0038e448017006416285e90536043a004c001000a006400480070029002600c80090112018c26687db07c2002c27386c7057e038c078828c80171f6c0e3840104a61b4c3c940098032004401184f909c21494005801b0b420a2426687131dd2038c76a80fd00120f7c653843e8017004c3ed83e319e2002c202401180320a2400840198032018a00dc6c90fc5006600c801b003a01cc0218a52803b006c00e80570259007600c801d008a295200ec01b003204e400b8a528037007409c811b0036011200ec08f09f2006452c800713ba022c167801c803701cc00d401d9dd20a8438a85630dd9006e08e80198142006408d89f3003603cc006401b8002006c08689f3099e023c85086e921a2457400c86eb0d5e121c0df821d00120c7c0218545003a1e0c3e8879105a20b9c8e486550d120d6c7d5401d80020ca200dc08f13e63e9470090a0803327e40038001011e01c400b89d51dd21c4c38a86c90d5e1e4c51b80231f4a27ca005c0b1005900060038001018a0f7400540018002002e013810100190006000804300e6034c06280190246044c08883e5001604ac3ed801c803303ac3d6400180b6000406980c500320f743d6401981a60374001801a8003000404280dc80030314091801f00320f742528021004a3fd405d80010545009606283dd01a60092010c0c50246034470b80fd0006104c03c812b00f618fa00fc01901a6031420d8423004e000c1ee87ad024603442528e93007a40fa00ec9d5002b0afc04b40118046133405286268007049c0014009815a000a003c06f0007001c01b80890006015c02d800900222e5439c804a8023000c0974009806e0224001804b006e0224001800700b6015c07a803b067d000e0038017006e000c021805700b604a43ae810500be1054041864d004200440998009002a467410e801c8023090c01f4003806e02240038057002e00dc02d83810ed600a400188bd020e2952001c007002e00dc02d83810ed6007c0118007002e000c08289150a16004408480fb020639ac7fa820d03f900a60038017006e016c1c0876b025200cc02b8f030232008c78d805100ee355c68a401f800e015c01b812900b6007c041802b0102021c32e826d072a0eb4395401f800e005c01081050702007a010c00301ee00dc41b8028803f001c00b89150eba3f0c01c801f0485001e01b8033000d) (q (ReplayFast.packedGroup 1 0x4b2000c019057e000408e8005000e000c01180430279000e00480a1001601d40518419097e000c30a400b80320b1c04c400981ce002401a80070032) (ReplayFast.packedGroup 0 0x8057000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33613 : (runProg 6 (evenMask 217) (s33613,get4 s33613 0) p33613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h28 h29 h30 h40 h48 h55 h64 h75 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s33613 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4566,(R Z7693 u28 28),(R u1 Z4 1)⟩,⟨Z976,(R Z5343 u90 90),Z976,Z976⟩,⟨Z2145,(R Z5827 u127 127),Z2145,Z2145⟩,⟨Z3357,(R Z6632 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4969 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5453 u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6076 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3642,(R Z6849 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z431 65),(R Z5094 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),(R (R Z5557 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6254 u28 28),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3861,(R Z7068 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5227 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,Z5667,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6426,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4291 u90 90),(R Z7419 u80 80),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4710 u117 117),(R (R Z7747 u28 28) u55 55),(R u65 Z25 65)⟩,⟨(R u30 Z1078 30),(R (R Z5362 u90 90) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2187,(R Z5964 u75 75),Z2187,Z2187⟩,⟨Z3417,Z6713,Z3417,Z3417⟩⟩,⟨⟨Z292,Z4989,Z292,Z292⟩,⟨(R Z1363 u28 28),(R Z5487 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2396 u112 112),Z6122,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3707,Z6889,Z3707,Z3707⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5119 u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1740,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1740,Z1740⟩,⟨(R u116 Z2709 116),(R Z6304 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3963,(R Z7138 u99 99),Z3963,Z3963⟩⟩,⟨⟨(R u1 Z814 1),Z5256,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z5705,Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z6478,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4370 u29 29) u93 93),(R (R Z7471 u80 80) u99 99),(R (R Z4370 u29 29) u93 93),(R (R Z4370 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4923 u29 29) u93 93),(R Z7820 u99 99),(R u1 Z41 1)⟩,⟨Z1121,(R Z5384 u90 90),Z1121,Z1121⟩,⟨(R (R Z2237 u75 75) u99 99),Z5998,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3498,(R Z6772 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z322 71),(R Z5046 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u48 (R u40 Z2459 40) 48),(R Z6168 u55 55),(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3760,(R Z6932 u80 80),Z3760,Z3760⟩⟩,⟨⟨Z612,(R Z5159 u84 84),Z612,Z612⟩,⟨Z1760,Z5600,Z1760,Z1760⟩,⟨(R u126 Z2818 126),(R (R Z6346 u55 55) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4147 u84 84),(R (R Z7237 u55 55) u75 75),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨Z873,Z5301,Z873,Z873⟩,⟨(R u7 Z1992 7),Z5750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3117 116),(R Z6532 u55 55),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4403 u29 29) u93 93),(R Z7528 u28 28),(R (R Z4403 u29 29) u93 93),(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4943 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1193,(R (R Z5419 u29 29) u93 93),Z1193,Z1193⟩,⟨(R Z2266 u12 12),Z6038,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3550,Z6807,Z3550,Z3550⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5073 u84 84) u90 90),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5538 u29 29) u93 93) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2560,(R (R Z6206 u75 75) u99 99),Z2560,Z2560⟩,⟨Z3808,(R (R Z6994 u28 28) u99 99),Z3808,Z3808⟩⟩,⟨⟨Z657,(R Z5199 u90 90),Z657,Z657⟩,⟨(R u40 Z1825 40),Z5622,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4246,(R Z7303 u80 80),Z4246,Z4246⟩⟩,⟨⟨Z917,(R (R Z5326 u90 90) u127 127),Z917,Z917⟩,⟨(R u57 Z2086 57),Z5790,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z6572,Z3320,Z3320⟩,⟨Z4446,(R Z7591 u28 28),Z4446,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R Z7715 u99 99),(R u1 Z12 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5348 u90 90) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5836 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,(R (R Z6650 u55 55) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z247,(R (R Z4974 u29 29) u93 93),Z247,Z247⟩,⟨(R u57 Z1239 57),Z5459,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z6090,Z2336,Z2336⟩,⟨Z3649,Z6859,Z3649,Z3649⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5104 u29 29) u84 84) u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),Z6264,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3866,(R Z7078 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5232 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,(R Z5671 u127 127),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6438,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4303 u90 90),(R (R Z7437 u80 80) u99 99),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4904 u84 84),(R (R (R Z7753 u28 28) u55 55) u99 99),(R u65 Z29 65)⟩,⟨(R u30 Z1087 30),(R Z5367 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2196,Z5974,Z2196,Z2196⟩,⟨Z3427,(R Z6733 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z296,Z4999,Z296,Z296⟩,⟨Z1378,(R Z5507 u127 127),Z1378,Z1378⟩,⟨(R u48 Z2407 48),(R Z6130 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3713,Z6893,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z587 76),(R Z5130 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1746,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1746,Z1746⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6314 u80 80),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z4074,(R Z7155 u99 99),Z4074,Z4074⟩⟩,⟨⟨(R u65 Z840 65),(R Z5267 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R u121 Z3048 121),(R Z6492 u55 55),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4376 u29 29) u93 93),(R Z7483 u80 80),(R (R Z4376 u29 29) u93 93),(R (R Z4376 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4927,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R (R Z5389 u90 90) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2241 u75 75) u99 99),Z6006,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3505,(R (R Z6783 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z329 71),(R Z5058 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5524 u29 29) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6178 u75 75),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3776,(R Z6943 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R Z625 u29 29),(R Z5166 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1764,Z5606,Z1764,Z1764⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6354,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R Z4166 u84 84),(R (R Z7254 u28 28) u75 75),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨Z882,(R Z5306 u127 127),Z882,Z882⟩,⟨(R u71 Z2023 71),Z5758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),(R Z6540 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R Z4411 u29 29) u93 93),(R Z7546 u99 99),(R (R Z4411 u29 29) u93 93),(R (R Z4411 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4948 u90 90) u117 117),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1200,(R (R Z5423 u29 29) u93 93),Z1200,Z1200⟩,⟨Z2276,Z6046,Z2276,Z2276⟩,⟨Z3569,Z6814,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5077 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1614,(R (R Z5542 u29 29) u93 93),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6220 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3827,(R Z7009 u99 99),Z3827,Z3827⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5204 u90 90) u117 117),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u40 Z1836 40),Z5629,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2949 121),(R Z6398 u55 55),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R Z7355 u28 28) u99 99),(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩,⟨⟨(R Z938 u3 3),(R (R (R Z5330 u29 29) u90 90) u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z2112 121),Z5802,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3324,Z6586,Z3324,Z3324⟩,⟨Z4478,(R Z7605 u99 99),Z4478,Z4478⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4610,(R Z7733 u28 28),(R u1 Z16 1)⟩,⟨Z1046,(R Z5352 u90 90),Z1046,Z1046⟩,⟨Z2167,(R Z5868 u127 127),Z2167,Z2167⟩,⟨Z3384,(R Z6670 u55 55),Z3384,Z3384⟩⟩,⟨⟨Z270,(R (R (R Z4978 u29 29) u93 93) u127 127),Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5472 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,(R Z6104 u75 75),Z2345,Z2345⟩,⟨Z3665,(R Z6866 u99 99),Z3665,Z3665⟩⟩,⟨⟨Z473,(R (R (R Z5110 u29 29) u84 84) u93 93),Z473,Z473⟩,⟨Z1718,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1718,Z1718⟩,⟨(R u116 Z2694 116),Z6280,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3881,(R Z7100 u99 99),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z725 7),Z5238,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1923 u117 117),Z5682,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3019 57),Z6450,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4311 u90 90) u127 127),(R (R Z7449 u28 28) u80 80),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4910 u84 84),(R Z7769 u99 99),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z5372 u90 90) u127 127),Z1103,Z1103⟩,⟨Z2207,Z5982,Z2207,Z2207⟩,⟨Z3443,(R (R Z6749 u75 75) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z308 7),(R Z5008 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1392 u75 75),(R (R Z5511 u29 29) u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2438,(R Z6142 u99 99),Z2438,Z2438⟩,⟨Z3722,Z6898,Z3722,Z3722⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R Z5146 u84 84),(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨Z1752,Z5590,Z1752,Z1752⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z6322 u80 80) u99 99),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z4116,(R (R (R Z7195 u75 75) u80 80) u99 99),Z4116,Z4116⟩⟩,⟨⟨(R u65 Z849 65),(R Z5276 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1974 u104 104),Z5723,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z3069 u127 127),(R Z6508 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4386 u29 29) u93 93),Z7497,(R (R Z4386 u29 29) u93 93),(R (R Z4386 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4934,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z6018,Z2245,Z2245⟩,⟨Z3519,(R Z6789 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z335 7),(R Z5062 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1562,(R (R Z5529 u29 29) u93 93),Z1562,Z1562⟩,⟨(R u57 Z2518 57),(R Z6186 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,Z6955,Z3784,Z3784⟩⟩,⟨⟨Z647,(R (R Z5188 u84 84) u117 117),Z647,Z647⟩,⟨(R Z1788 u3 3),(R Z5613 u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z6362 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R (R Z4199 u29 29) u93 93),(R (R Z7271 u55 55) u75 75),(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨Z897,(R Z5311 u127 127),Z897,Z897⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5776,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6548 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R (R Z4416 u29 29) u93 93),(R Z7563 u55 55),(R (R Z4416 u29 29) u93 93),(R (R Z4416 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z4952 u29 29) u93 93),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1206,(R (R Z5428 u29 29) u93 93),Z1206,Z1206⟩,⟨(R u76 Z2283 76),Z6056,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3609,(R Z6832 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5082 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5548 u29 29) u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2598 116),(R (R Z6232 u55 55) u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3833,(R (R Z7021 u55 55) u99 99),Z3833,Z3833⟩⟩,⟨⟨Z696,(R (R Z5208 u29 29) u93 93),Z696,Z696⟩,⟨(R u116 Z1864 116),Z5645,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2953 121),Z6408,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4267 u90 90),(R Z7398 u80 80),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩,⟨⟨(R Z943 u3 3),(R (R (R Z5335 u29 29) u90 90) u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u121 Z2121 121),(R Z5806 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3333,(R Z6600 u55 55),Z3333,Z3333⟩,⟨Z4502,(R Z7633 u28 28),Z4502,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4674,(R (R Z7741 u28 28) u99 99),(R u65 Z20 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5357 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨Z3390,(R Z6698 u55 55),Z3390,Z3390⟩⟩,⟨⟨Z288,Z4983,Z288,Z288⟩,⟨(R (R Z1312 u28 28) u58 58),Z5479,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2384 126),Z6114,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3689,Z6885,Z3689,Z3689⟩⟩,⟨⟨Z484,(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),Z484,Z484⟩,⟨Z1726,(R (R Z5578 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u116 Z2700 116),(R Z6296 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3885,(R Z7127 u55 55),Z3885,Z3885⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5245,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u40 Z1937 40),(R Z5686 u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3029 57),Z6464,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4322,(R (R Z7461 u80 80) u99 99),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4919 u84 84),(R Z7799 u99 99),(R u1 Z37 1)⟩,⟨Z1109,(R Z5379 u90 90),Z1109,Z1109⟩,⟨Z2213,(R Z5990 u28 28),Z2213,Z2213⟩,⟨Z3471,(R Z6761 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z5019,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u76 Z1430 76),(R (R Z5516 u29 29) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6154,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3737,Z6918,Z3737,Z3737⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5152 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1756,Z5595,Z1756,Z1756⟩,⟨(R u126 Z2812 126),(R Z6334 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4131 u84 84),(R Z7216 u75 75),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5284 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5731 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6520,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4392 u29 29) u93 93),Z7518,(R (R Z4392 u29 29) u93 93),(R (R Z4392 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4939 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,(R (R Z5407 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u48 Z2253 48),Z6030,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3545,Z6798,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z339 7),(R Z5067 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1585,(R (R Z5533 u29 29) u93 93),Z1585,Z1585⟩,⟨(R u121 Z2541 121),(R (R Z6196 u28 28) u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3801,(R Z6981 u55 55),Z3801,Z3801⟩⟩,⟨⟨Z652,(R Z5195 u90 90),Z652,Z652⟩,⟨(R u40 Z1819 40),Z5617,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2917 116),Z6370,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4214,(R Z7293 u80 80),Z4214,Z4214⟩⟩,⟨⟨(R Z913 u84 84),(R Z5316 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5782 u127 127),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z6560 u28 28),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨Z4422,Z7584,Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1223,Z5443,Z1223,Z1223⟩,⟨Z2295,(R Z6064 u28 28),Z2295,Z2295⟩,⟨Z3632,(R (R Z6841 u28 28) u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R (R Z5553 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3854,Z7057,Z3854,Z3854⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5223 u29 29) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1879,Z5658,Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z6418,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4278 u90 90),(R Z7408 u80 80),(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2128 121),Z5814,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z6620,Z3351,Z3351⟩,⟨(R Z4539 u117 117),(R Z7684 u55 55),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4570,(R Z7694 u28 28),(R u1 Z5 1)⟩,⟨Z982,(R Z5344 u90 90),Z982,Z982⟩,⟨Z2151,(R Z5828 u117 117),Z2151,Z2151⟩,⟨Z3359,(R Z6638 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4970 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5455,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2325,Z6078,Z2325,Z2325⟩,⟨Z3644,Z6852,Z3644,Z3644⟩⟩,⟨⟨(R Z436 u75 75),(R Z5096 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u65 Z1694 65),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z6256 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3862,(R (R Z7072 u28 28) u80 80),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5229 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1897,(R Z5668 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6428,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4294 u90 90),(R (R Z7427 u80 80) u99 99),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4722,(R (R Z7748 u28 28) u99 99),(R u65 Z26 65)⟩,⟨Z1079,(R Z5363 u90 90),Z1079,Z1079⟩,⟨Z2188,Z5968,Z2188,Z2188⟩,⟨Z3422,Z6715,Z3422,Z3422⟩⟩,⟨⟨Z293,(R Z4990 u127 127),Z293,Z293⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6124,Z2401,Z2401⟩,⟨Z3708,Z6890,Z3708,Z3708⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z5121 u84 84),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1741,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1741,Z1741⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6308 u80 80),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨(R Z4050 u84 84),(R Z7145 u99 99),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5257 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,(R Z5707 u127 127),Z1959,Z1959⟩,⟨(R u57 Z3034 57),Z6480,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4371 u29 29) u93 93),(R (R (R Z7473 u55 55) u80 80) u99 99),(R (R Z4371 u29 29) u93 93),(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4924,(R Z7827 u99 99),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R Z5385 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2238 u75 75),Z6000,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3500,(R Z6779 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z324 71),(R Z5051 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5521 u29 29) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u48 Z2461 48),(R Z6172 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3762,(R (R Z6936 u28 28) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5161 u84 84) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1761,Z5602,Z1761,Z1761⟩,⟨Z2857,(R (R Z6348 u55 55) u80 80),Z2857,Z2857⟩,⟨(R Z4150 u84 84),(R (R Z7247 u55 55) u75 75),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨Z875,(R Z5302 u127 127),Z875,Z875⟩,⟨(R u7 Z1995 7),(R Z5752 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),(R Z6534 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R Z7530 u28 28) u55 55),(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R (R Z4406 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4944 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1195,(R (R Z5420 u29 29) u93 93),Z1195,Z1195⟩,⟨Z2270,Z6040,Z2270,Z2270⟩,⟨Z3551,(R Z6808 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5539 u29 29) u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6208 u75 75) u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3809,(R Z6995 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z663,(R Z5200 u90 90),Z663,Z663⟩,⟨(R u40 Z1829 40),Z5623,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z2946 57),Z6386,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4250 u127 127),Z7316,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩,⟨⟨Z919,(R (R (R Z5327 u29 29) u90 90) u93 93),Z919,Z919⟩,⟨(R u57 Z2089 57),Z5793,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z6574 u99 99),Z3321,Z3321⟩,⟨Z4450,(R Z7593 u28 28),Z4450,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4590,(R (R Z7717 u55 55) u99 99),(R u1 Z13 1)⟩,⟨Z1023,(R Z5349 u90 90),Z1023,Z1023⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5837 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3376,(R (R Z6652 u55 55) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z267,(R (R (R Z4975 u29 29) u93 93) u117 117),Z267,Z267⟩,⟨(R u57 Z1244 57),Z5461,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,Z6092,Z2339,Z2339⟩,⟨Z3651,Z6860,Z3651,Z3651⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5105 u29 29) u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1706 u99 99),(R (R Z5563 u29 29) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2646 116),(R Z6268 u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3868,(R Z7085 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5233 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1920 u117 117),Z5672,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4307 u90 90),(R (R Z7443 u55 55) u80 80),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4905 u84 84) u90 90),(R Z7763 u28 28),(R u65 Z30 65)⟩,⟨Z1088,(R Z5368 u90 90),Z1088,Z1088⟩,⟨Z2198,Z5976,Z2198,Z2198⟩,⟨Z3428,Z6740,Z3428,Z3428⟩⟩,⟨⟨Z297,Z5004,Z297,Z297⟩,⟨(R Z1388 u75 75),(R Z5508 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u48 Z2409 48),Z6134,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3716,(R Z6894 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z588 76),(R Z5139 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1749,Z5587,Z1749,Z1749⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6316 u80 80),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z4080,(R (R Z7157 u55 55) u99 99),Z4080,Z4080⟩⟩,⟨⟨(R u65 Z843 65),Z5271,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1971 u104 104),(R Z5716 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3058 121),Z6500,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4380 u29 29) u93 93),(R (R Z7485 u55 55) u80 80),(R (R Z4380 u29 29) u93 93),(R (R Z4380 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4931,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z5391 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z3506,(R Z6785 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R (R Z5526 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2507,(R Z6180 u75 75),Z2507,Z2507⟩,⟨Z3778,(R (R Z6945 u55 55) u80 80),Z3778,Z3778⟩⟩,⟨⟨Z629,(R (R Z5171 u84 84) u127 127),Z629,Z629⟩,⟨Z1773,Z5608,Z1773,Z1773⟩,⟨(R (R Z2876 u87 87) u127 127),Z6356,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4170 u84 84),(R (R (R Z7256 u28 28) u55 55) u75 75),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨Z885,(R Z5308 u117 117),Z885,Z885⟩,⟨(R (R Z2024 u99 99) u104 104),Z5759,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3204 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R Z4412 u29 29) u93 93),(R Z7548 u99 99),(R (R Z4412 u29 29) u93 93),(R (R Z4412 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4949 u90 90),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1201,(R (R Z5425 u29 29) u93 93),Z1201,Z1201⟩,⟨(R u76 Z2277 76),Z6048,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3570,Z6818,Z3570,Z3570⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5078 u84 84) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1637,(R (R Z5543 u29 29) u93 93),Z1637,Z1637⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6222 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3828,Z7012,Z3828,Z3828⟩⟩,⟨⟨Z683,(R Z5205 u90 90),Z683,Z683⟩,⟨(R u116 Z1858 116),Z5630,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2950 121),(R Z6400 u55 55),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z4260 u29 29) u90 90) u93 93),(R (R Z7361 u28 28) u55 55),(R (R (R Z4260 u29 29) u90 90) u93 93),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩,⟨⟨(R Z940 u3 3),(R (R (R Z5331 u29 29) u90 90) u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u121 Z2115 121),(R Z5803 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z6588,Z3326,Z3326⟩,⟨Z4490,(R Z7614 u99 99),Z4490,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4614,(R (R Z7734 u28 28) u99 99),(R u1 Z17 1)⟩,⟨(R Z1047 u29 29),(R Z5353 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2171,(R (R Z5871 u117 117) u127 127),Z2171,Z2171⟩,⟨Z3385,(R Z6672 u55 55),Z3385,Z3385⟩⟩,⟨⟨Z273,Z4979,Z273,Z273⟩,⟨(R u121 Z1277 121),Z5473,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z6108,Z2346,Z2346⟩,⟨Z3670,Z6878,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1720,(R (R Z5574 u29 29) u93 93),Z1720,Z1720⟩,⟨(R u116 Z2695 116),Z6284,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3882,(R Z7111 u99 99),Z3882,Z3882⟩⟩,⟨⟨(R u71 Z745 71),Z5239,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,(R Z5683 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6452,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4316 u29 29) u93 93),(R Z7453 u80 80),(R (R Z4316 u29 29) u93 93),(R (R Z4316 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4912 u84 84),Z7772,(R u65 Z34 65)⟩,⟨Z1105,(R Z5373 u90 90),Z1105,Z1105⟩,⟨Z2209,Z5984,Z2209,Z2209⟩,⟨Z3445,(R Z6751 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z314 7),Z5009,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1393 u75 75),(R (R Z5512 u29 29) u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2440,(R Z6144 u99 99),Z2440,Z2440⟩,⟨Z3729,(R Z6900 u55 55),Z3729,Z3729⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R Z5147 u84 84) u127 127),(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨Z1753,Z5592,Z1753,Z1753⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z6324 u80 80) u99 99),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨(R Z4123 u84 84),(R Z7202 u75 75),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),Z5277,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,Z5727,Z1975,Z1975⟩,⟨Z3071,Z6510,Z3071,Z3071⟩,⟨(R (R Z4387 u29 29) u93 93),(R Z7502 u28 28),(R (R Z4387 u29 29) u93 93),(R (R Z4387 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4935,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5403 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2247 48),Z6020,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3522,(R Z6790 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z336 7),(R Z5063 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1571,(R (R Z5530 u29 29) u93 93),Z1571,Z1571⟩,⟨(R u57 Z2522 57),(R Z6188 u75 75),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3786,(R Z6961 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1790 u3 3),Z5614,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 Z2905 116),(R Z6364 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R (R Z4200 u29 29) u93 93),(R (R Z7274 u75 75) u99 99),(R (R Z4200 u29 29) u93 93),(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨Z909,(R Z5312 u127 127),Z909,Z909⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5777,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z6554 u28 28),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨(R (R (R Z4418 u29 29) u93 93) u127 127),(R Z7568 u28 28),(R (R (R Z4418 u29 29) u93 93) u127 127),(R (R (R Z4418 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4954,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1207,(R (R Z5429 u29 29) u93 93),Z1207,Z1207⟩,⟨(R u76 Z2284 76),Z6058,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3610,Z6835,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5083 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5549 u29 29) u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2602 116),(R Z6234 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3835,Z7031,Z3835,Z3835⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5216,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5648 u117 117),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2954 121),(R Z6410 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4271 u90 90),(R Z7400 u80 80),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩,⟨⟨Z958,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z958,Z958⟩,⟨(R u121 Z2123 121),Z5809,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3335,(R Z6602 u99 99),Z3335,Z3335⟩,⟨Z4506,(R (R Z7651 u28 28) u55 55),Z4506,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4682,(R Z7742 u28 28),(R u65 Z21 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5358 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2183,Z5958,Z2183,Z2183⟩,⟨Z3412,(R Z6700 u55 55),Z3412,Z3412⟩⟩,⟨⟨Z289,Z4985,Z289,Z289⟩,⟨Z1341,(R Z5480 u127 127),Z1341,Z1341⟩,⟨(R u126 Z2391 126),Z6116,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3690,(R Z6886 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R Z491 u90 90),(R Z5115 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1729,(R (R Z5579 u29 29) u93 93),Z1729,Z1729⟩,⟨(R u116 Z2703 116),(R Z6298 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R Z3903 u84 84),(R Z7129 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u48 Z774 48),(R Z5246 u127 127),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5701 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),(R Z6466 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4334,(R Z7464 u80 80),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4920 u84 84) u127 127),(R Z7800 u99 99),(R u1 Z38 1)⟩,⟨Z1114,(R Z5380 u90 90),Z1114,Z1114⟩,⟨Z2216,(R Z5992 u28 28),Z2216,Z2216⟩,⟨Z3472,(R Z6764 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z318 71),Z5023,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u76 Z1439 76),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6156,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3738,(R Z6922 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z599,(R Z5155 u84 84),Z599,Z599⟩,⟨Z1757,Z5596,Z1757,Z1757⟩,⟨(R u126 Z2813 126),(R Z6336 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4138 u84 84),(R (R Z7217 u28 28) u75 75),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z859,Z5286,Z859,Z859⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5738,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6522,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4398 u29 29) u93 93),(R Z7523 u28 28),(R (R Z4398 u29 29) u93 93),(R (R Z4398 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4940 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R Z5409 u90 90),Z1187,Z1187⟩,⟨(R u48 Z2254 48),Z6032,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3546,(R Z6799 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z340 7),(R Z5070 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5534 u29 29) u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2542 121),(R Z6198 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,(R Z6982 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z653,(R Z5196 u90 90),Z653,Z653⟩,⟨Z1820,Z5619,Z1820,Z1820⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6374 u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4231,(R (R Z7297 u28 28) u80 80),Z4231,Z4231⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5319 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5783 u117 117),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3317,(R (R Z6566 u28 28) u55 55),Z3317,Z3317⟩,⟨Z4430,(R Z7588 u28 28),Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4966 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1224,Z5446,Z1224,Z1224⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3633,(R Z6842 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R (R Z5554 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z6244,Z2629,Z2629⟩,⟨Z3858,(R Z7058 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5224 u29 29) u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1885,(R Z5659 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z6420,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4279 u90 90),(R Z7412 u80 80),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5340 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2131,(R Z5815 u127 127),Z2131,Z2131⟩,⟨Z3352,(R Z6626 u55 55),Z3352,Z3352⟩,⟨Z4542,(R Z7688 u28 28),Z4542,Z4542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4578,(R Z7705 u99 99),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5346 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5829,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,(R Z6642 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4971 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5456,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2332,Z6080,Z2332,Z2332⟩,⟨Z3645,(R Z6856 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z440,(R (R (R Z5102 u29 29) u84 84) u93 93),Z440,Z440⟩,⟨(R u65 Z1695 65),(R (R Z5560 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),Z6260,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3863,(R Z7074 u80 80),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5230 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1899,Z5669,Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z6434,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R (R Z7433 u55 55) u80 80),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4726 u127 127),(R (R Z7750 u28 28) u99 99),(R u65 Z27 65)⟩,⟨(R u30 Z1081 30),(R Z5364 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2189,(R Z5970 u80 80),Z2189,Z2189⟩,⟨Z3424,(R Z6716 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z294,Z4991,Z294,Z294⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R u48 Z2402 48),Z6126,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3710,(R Z6891 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z5123 u84 84) u117 117),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1743,(R (R Z5584 u29 29) u93 93),Z1743,Z1743⟩,⟨(R u116 (R Z2715 u84 84) 116),(R (R Z6310 u28 28) u80 80),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨(R (R Z4067 u29 29) u93 93),Z7148,(R (R Z4067 u29 29) u93 93),(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z821 1),Z5262,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨(R u121 Z3046 121),Z6484,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4374 u29 29) u93 93),(R Z7475 u80 80),(R (R Z4374 u29 29) u93 93),(R (R Z4374 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4925,Z7837,(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),(R Z5387 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z6002 u99 99),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3501,(R Z6780 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z326 71),Z5054,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5522 u29 29) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u48 (R u40 Z2463 40) 48),(R (R Z6174 u75 75) u80 80),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3763,(R (R Z6939 u80 80) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z621,(R Z5163 u84 84),Z621,Z621⟩,⟨Z1762,Z5603,Z1762,Z1762⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6350,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4151 u84 84),(R (R Z7249 u28 28) u75 75),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩,⟨⟨Z877,(R Z5303 u117 117),Z877,Z877⟩,⟨(R u71 Z2018 71),Z5753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z7532 u99 99),(R (R (R Z4407 u29 29) u93 93) u117 117),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4946 u90 90),Z141,Z141⟩,⟨Z1197,(R (R Z5421 u29 29) u93 93),Z1197,Z1197⟩,⟨Z2271,(R Z6042 u80 80),Z2271,Z2271⟩,⟨Z3564,Z6810,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5075 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,(R (R Z5540 u29 29) u93 93),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6212 u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R Z6997 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u30 Z664 30),(R Z5202 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u40 Z1831 40),Z5626,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2947 57),Z6390,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4254 u90 90),(R Z7322 u28 28),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩,⟨⟨Z922,(R (R (R Z5328 u29 29) u90 90) u93 93),Z922,Z922⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z6576 u99 99),Z3322,Z3322⟩,⟨Z4470,(R Z7594 u28 28),Z4470,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4598,Z7727,(R u1 Z14 1)⟩,⟨Z1027,(R Z5350 u90 90),Z1027,Z1027⟩,⟨Z2164,Z5860,Z2164,Z2164⟩,⟨Z3380,Z6660,Z3380,Z3380⟩⟩,⟨⟨Z268,(R (R Z4976 u29 29) u93 93),Z268,Z268⟩,⟨(R u57 Z1250 57),Z5462,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2342,(R Z6098 u55 55),Z2342,Z2342⟩,⟨Z3661,(R Z6863 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1712,(R (R Z5564 u29 29) u93 93),Z1712,Z1712⟩,⟨(R Z2665 u99 99),Z6272,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3875,(R Z7088 u99 99),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1921 u117 117),Z5678,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6446 u55 55),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4308 u90 90),(R (R Z7445 u28 28) u80 80),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4907 u29 29) u84 84) u93 93),(R (R Z7765 u28 28) u55 55),(R u65 Z31 65)⟩,⟨(R u30 Z1090 30),(R Z5370 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3430,(R Z6741 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z298,Z5006,Z298,Z298⟩,⟨(R Z1390 u75 75),(R (R Z5509 u29 29) u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u48 Z2411 48),Z6136,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3718,Z6895,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z592 76),(R Z5140 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1750,Z5588,Z1750,Z1750⟩,⟨Z2738,(R Z6318 u80 80),Z2738,Z2738⟩,⟨Z4086,(R (R Z7189 u75 75) u80 80),Z4086,Z4086⟩⟩,⟨⟨(R u65 Z845 65),Z5272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1972 u104 104),Z5717,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3059 121),Z6502,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4382 u29 29) u93 93),(R Z7491 u28 28),(R (R Z4382 u29 29) u93 93),(R (R Z4382 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4932,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5394 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2243 48),Z6014,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3509,(R (R Z6786 u80 80) u99 99),Z3509,Z3509⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5060 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1558,(R (R Z5527 u29 29) u93 93),Z1558,Z1558⟩,⟨(R u57 Z2509 57),(R Z6182 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,(R Z6949 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z632,(R Z5181 u84 84),Z632,Z632⟩,⟨Z1782,Z5611,Z1782,Z1782⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6358,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4178 u84 84),(R (R Z7258 u75 75) u99 99),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩,⟨⟨Z887,(R (R Z5309 u117 117) u127 127),Z887,Z887⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5760 u127 127),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u126 Z3205 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R Z4414 u29 29) u93 93),(R Z7549 u99 99),(R (R Z4414 u29 29) u93 93),(R (R Z4414 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4950 u90 90),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1203,(R (R Z5426 u29 29) u93 93),Z1203,Z1203⟩,⟨(R u76 Z2278 76),Z6050,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3572,(R Z6829 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z387,(R (R Z5079 u84 84) u90 90),Z387,Z387⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5546 u29 29) u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2589 116),(R Z6224 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3829,(R Z7018 u99 99),Z3829,Z3829⟩⟩,⟨⟨Z685,(R Z5206 u90 90),Z685,Z685⟩,⟨Z1859,Z5640,Z1859,Z1859⟩,⟨(R u121 Z2951 121),Z6404,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4262 u90 90),(R Z7380 u99 99),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩,⟨⟨(R Z941 u3 3),(R (R (R Z5332 u29 29) u90 90) u93 93),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u121 Z2117 121),Z5804,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3327,Z6590,Z3327,Z3327⟩,⟨Z4494,(R Z7615 u99 99),Z4494,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4618 u127 127),(R Z7737 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1049 u29 29),(R Z5354 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2173,(R Z5872 u127 127),Z2173,Z2173⟩,⟨Z3386,Z6690,Z3386,Z3386⟩⟩,⟨⟨Z286,Z4980,Z286,Z286⟩,⟨(R (R Z1282 u90 90) u93 93),Z5475,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2380 126),(R Z6110 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3672,(R Z6880 u55 55),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1723,(R (R Z5575 u29 29) u93 93),Z1723,Z1723⟩,⟨(R u116 Z2697 116),(R Z6292 u55 55),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3883,(R Z7117 u55 55),Z3883,Z3883⟩⟩,⟨⟨(R u71 Z746 71),Z5241,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1925 40),Z5684,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3021 57),(R Z6456 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4318,(R Z7457 u80 80),Z4318,Z4318⟩⟩⟩,⟨⟨⟨Z35,(R Z4915 u84 84),(R Z7778 u99 99),Z35⟩,⟨Z1106,(R Z5376 u90 90),Z1106,Z1106⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨Z3469,(R Z6756 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z315 7),Z5010,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u76 Z1426 76),(R (R Z5513 u29 29) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6146,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3733,(R (R Z6902 u75 75) u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5148 u84 84),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1754,Z5593,Z1754,Z1754⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6326 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4126 u84 84) u90 90),(R (R Z7205 u28 28) u75 75),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z853 65),Z5279,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1976 u104 104),(R Z5728 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6512,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R (R Z4388 u29 29) u93 93),(R Z7512 u28 28),(R (R Z4388 u29 29) u93 93),(R (R Z4388 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4937 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5405 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2248 48),(R Z6026 u55 55),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3524,Z6793,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z337 7),(R Z5064 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1574 u29 29),(R (R (R Z5531 u29 29) u93 93) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2525 57),(R Z6192 u75 75),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3787,(R Z6964 u99 99),Z3787,Z3787⟩⟩,⟨⟨(R Z650 u93 93),(R Z5193 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1791 u3 3),Z5615,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2908,Z6366,Z2908,Z2908⟩,⟨Z4206,(R (R Z7275 u75 75) u99 99),Z4206,Z4206⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5313 u29 29) u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z2042 40),(R Z5778 u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z6556 u28 28),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨(R (R (R Z4419 u29 29) u93 93) u127 127),(R Z7578 u28 28),(R (R (R Z4419 u29 29) u93 93) u127 127),(R (R (R Z4419 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4955,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1208,Z5435,Z1208,Z1208⟩,⟨(R u76 Z2288 76),Z6060,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3613,(R Z6839 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5085 u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z5550 u29 29) u93 93) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2605,(R Z6236 u80 80),Z2605,Z2605⟩,⟨Z3837,Z7054,Z3837,Z3837⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5221 u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6412 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4274 u90 90),(R (R Z7401 u28 28) u80 80),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5337 u29 29) u90 90) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5810 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,(R Z6604 u99 99),Z3337,Z3337⟩,⟨(R Z4510 u127 127),(R Z7669 u99 99),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4694 u117 117),(R Z7744 u28 28),(R u65 Z22 65)⟩,⟨Z1076,(R Z5360 u90 90),Z1076,Z1076⟩,⟨Z2185,Z5960,Z2185,Z2185⟩,⟨Z3413,(R Z6706 u55 55),Z3413,Z3413⟩⟩,⟨⟨Z290,Z4986,Z290,Z290⟩,⟨Z1355,Z5482,Z1355,Z1355⟩,⟨(R u126 Z2393 126),Z6118,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3691,Z6887,Z3691,Z3691⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z5116 u84 84),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1734,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1734,Z1734⟩,⟨(R u116 Z2704 116),(R Z6300 u80 80),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3915,(R (R Z7130 u28 28) u99 99),Z3915,Z3915⟩⟩,⟨⟨(R Z779 u12 12),Z5249,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1955,(R Z5702 u117 117),Z1955,Z1955⟩,⟨(R u57 Z3031 57),(R Z6468 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4346,(R Z7465 u80 80),Z4346,Z4346⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4921 u90 90),(R (R Z7802 u55 55) u99 99),(R u1 Z39 1)⟩,⟨Z1115,(R (R Z5381 u90 90) u127 127),Z1115,Z1115⟩,⟨Z2221,Z5994,Z2221,Z2221⟩,⟨Z3489,(R Z6769 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z319 71),Z5044,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5518 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6160,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3739,(R Z6925 u99 99),Z3739,Z3739⟩⟩,⟨⟨Z603,(R (R Z5156 u84 84) u127 127),Z603,Z603⟩,⟨Z1758,(R Z5597 u127 127),Z1758,Z1758⟩,⟨(R u126 Z2815 126),(R Z6338 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4142 u84 84),(R (R Z7220 u75 75) u99 99),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z864,(R Z5288 u117 117),Z864,Z864⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5741,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u116 Z3105 116),Z6524,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R Z4399 u29 29) u93 93),(R (R Z7524 u28 28) u99 99),(R (R Z4399 u29 29) u93 93),(R (R Z4399 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4941 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1189,(R (R Z5416 u90 90) u127 127),Z1189,Z1189⟩,⟨Z2256,(R Z6034 u75 75),Z2256,Z2256⟩,⟨Z3547,Z6802,Z3547,Z3547⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5071 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5536 u29 29) u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6200 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R Z6991 u55 55),Z3805,Z3805⟩⟩,⟨⟨Z654,(R Z5197 u90 90),Z654,Z654⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R Z6376 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4239 u117 117),(R Z7299 u80 80),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5321 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z2053 40),Z5786,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3318,(R (R Z6568 u28 28) u55 55),Z3318,Z3318⟩,⟨Z4434,(R Z7589 u28 28),Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4967 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1228,Z5449,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),Z6070,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3635,(R Z6844 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z422 65),(R Z5091 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,Z6248,Z2633,Z2633⟩,⟨Z3859,(R Z7061 u99 99),Z3859,Z3859⟩⟩,⟨⟨Z705,(R (R Z5225 u29 29) u93 93),Z705,Z705⟩,⟨Z1888,Z5661,Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z6422 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4283 u90 90),(R (R Z7413 u28 28) u80 80),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩,⟨⟨Z971,(R Z5341 u90 90),Z971,Z971⟩,⟨Z2136,(R Z5816 u127 127),Z2136,Z2136⟩,⟨Z3353,(R Z6628 u55 55),Z3353,Z3353⟩,⟨Z4554,(R Z7689 u28 28),Z4554,Z4554⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4582,Z7708,(R u1 Z7 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5347 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5832 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z6644 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4973 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨Z2334,Z6086,Z2334,Z2334⟩,⟨Z3647,Z6857,Z3647,Z3647⟩⟩,⟨⟨Z459,(R (R (R Z5103 u29 29) u84 84) u93 93),Z459,Z459⟩,⟨(R u65 Z1703 65),(R (R Z5561 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2643 116),Z6262,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3864,(R (R Z7075 u80 80) u99 99),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z5670,Z1902,Z1902⟩,⟨(R u121 Z2964 121),Z6436,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4302 u90 90),(R (R Z7434 u28 28) u80 80),(R Z4302 u90 90),(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4730 u127 127),(R (R Z7751 u28 28) u99 99),(R u65 Z28 65)⟩,⟨Z1082,(R Z5365 u90 90),Z1082,Z1082⟩,⟨Z2194,(R Z5972 u80 80),Z2194,Z2194⟩,⟨Z3425,Z6728,Z3425,Z3425⟩⟩,⟨⟨Z295,Z4997,Z295,Z295⟩,⟨Z1372,(R Z5502 u127 127),Z1372,Z1372⟩,⟨(R u48 Z2404 48),Z6128,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3712,Z6892,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5126 u84 84) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1744,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1744,Z1744⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6312 u28 28) u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R (R Z4068 u29 29) u93 93),(R Z7152 u99 99),(R (R Z4068 u29 29) u93 93),(R (R Z4068 u29 29) u93 93)⟩⟩,⟨⟨(R u1 Z823 1),Z5265,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,Z5714,Z1968,Z1968⟩,⟨(R u121 Z3047 121),(R Z6490 u55 55),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4375 u29 29) u93 93),(R Z7476 u80 80),(R (R Z4375 u29 29) u93 93),(R (R Z4375 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4926,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R Z5388 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6004 u99 99),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3503,(R Z6782 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5057 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5523 u29 29) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R (R Z6176 u75 75) u80 80),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3775,(R Z6942 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z5164 u84 84) u127 127),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1763,Z5605,Z1763,Z1763⟩,⟨(R (R Z2874 u87 87) u117 117),Z6352,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4154 u84 84),(R (R (R Z7250 u28 28) u75 75) u99 99),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨Z879,Z5305,Z879,Z879⟩,⟨(R u71 Z2019 71),Z5755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),(R Z6538 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z7539 u99 99),(R (R (R Z4408 u29 29) u93 93) u117 117),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z157,(R Z4947 u90 90),Z157,Z157⟩,⟨Z1199,(R (R Z5422 u29 29) u93 93),Z1199,Z1199⟩,⟨(R u76 Z2272 76),(R Z6044 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3568,(R Z6811 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5076 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1609 30),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6218 u75 75),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3826,(R Z6998 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u30 Z666 30),(R Z5203 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1833,Z5627,Z1833,Z1833⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6392,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4258 u29 29) u90 90) u93 93),(R Z7354 u28 28),(R (R (R Z4258 u29 29) u90 90) u93 93),(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩,⟨⟨Z926,(R (R (R Z5329 u29 29) u90 90) u93 93),Z926,Z926⟩,⟨(R u57 Z2099 57),(R Z5795 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3323,Z6580,Z3323,Z3323⟩,⟨Z4474,(R (R Z7596 u28 28) u55 55),Z4474,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4602,(R Z7729 u55 55),(R u1 Z15 1)⟩,⟨(R Z1044 u29 29),(R (R Z5351 u90 90) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2166,(R Z5862 u127 127),Z2166,Z2166⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩,⟨⟨Z269,(R (R Z4977 u29 29) u93 93),Z269,Z269⟩,⟨(R u57 Z1251 57),(R Z5463 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2344,(R Z6100 u55 55),Z2344,Z2344⟩,⟨Z3663,(R Z6865 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1713,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1713,Z1713⟩,⟨(R u116 Z2693 116),Z6278,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3880,(R Z7097 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u7 Z723 7),Z5235,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1922 u117 117),(R Z5679 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3018,(R Z6448 u55 55),Z3018,Z3018⟩,⟨(R (R Z4310 u90 90) u127 127),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4908 u84 84),(R (R Z7767 u28 28) u55 55),(R u65 Z32 65)⟩,⟨(R Z1099 u54 54),(R Z5371 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2206,Z5980,Z2206,Z2206⟩,⟨Z3441,Z6745,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z304 7),Z5007,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1391 u75 75),(R (R Z5510 u29 29) u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2413,Z6138,Z2413,Z2413⟩,⟨Z3719,Z6897,Z3719,Z3719⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R Z5145 u84 84),(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨Z1751,Z5589,Z1751,Z1751⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6320 u80 80),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z4114,(R (R Z7194 u75 75) u80 80),Z4114,Z4114⟩⟩,⟨⟨(R u65 Z847 65),Z5275,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1973 u104 104),Z5719,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3060 121),(R Z6506 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4383 u29 29) u93 93),(R Z7494 u99 99),(R (R Z4383 u29 29) u93 93),(R (R Z4383 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4933 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R Z5395 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,Z6016,Z2244,Z2244⟩,⟨Z3512,(R Z6787 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z334,(R Z5061 u84 84),Z334,Z334⟩,⟨Z1560,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1560,Z1560⟩,⟨(R u57 Z2512 57),(R Z6184 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,(R Z6952 u99 99),Z3782,Z3782⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5182 u84 84) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1787 u3 3),Z5612,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2878,Z6360,Z2878,Z2878⟩,⟨(R Z4191 u90 90),(R (R Z7265 u75 75) u99 99),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z889,Z5310,Z889,Z889⟩,⟨(R u40 Z2036 40),(R Z5764 u117 117),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 Z3207 126),(R Z6546 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R (R Z4415 u29 29) u93 93),Z7561,(R (R Z4415 u29 29) u93 93),(R (R Z4415 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z4951 u90 90) u127 127),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1205,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1205,Z1205⟩,⟨Z2282,Z6052,Z2282,Z2282⟩,⟨Z3575,Z6831,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5080 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5547 u29 29) u93 93) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2590 116),(R (R Z6230 u55 55) u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3830,(R Z7019 u99 99),Z3830,Z3830⟩⟩,⟨⟨Z687,(R (R Z5207 u90 90) u127 127),Z687,Z687⟩,⟨(R u116 Z1860 116),Z5644,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2952 121),Z6406,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4266 u90 90),Z7392,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨(R Z942 u3 3),(R (R (R Z5334 u29 29) u90 90) u93 93),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u121 Z2119 121),Z5805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,Z6592,Z3328,Z3328⟩,⟨(R Z4498 u117 117),Z7627,(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4646 u127 127),(R (R Z7740 u28 28) u55 55),(R u65 Z19 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5355 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2177,Z5954,Z2177,Z2177⟩,⟨Z3388,Z6692,Z3388,Z3388⟩⟩,⟨⟨Z287,Z4981,Z287,Z287⟩,⟨(R u30 Z1305 30),Z5476,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2382 126),(R Z6112 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3677,(R Z6884 u75 75),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1724,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2698 116),(R Z6294 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3884,(R Z7121 u99 99),Z3884,Z3884⟩⟩,⟨⟨(R u71 Z751 71),Z5244,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1928 40),Z5685,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3022 57),Z6460,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4319,(R Z7458 u80 80),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4917 u84 84) u117 117),Z7791,(R u1 Z36 1)⟩,⟨Z1108,(R Z5377 u90 90),Z1108,Z1108⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨Z3470,(R (R Z6757 u75 75) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z316 7),Z5018,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1427,(R (R Z5515 u29 29) u93 93),Z1427,Z1427⟩,⟨(R Z2449 u112 112),Z6148,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3735,(R (R Z6916 u55 55) u75 75),Z3735,Z3735⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),(R Z5151 u84 84),(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨Z1755,(R Z5594 u117 117),Z1755,Z1755⟩,⟨(R u126 Z2809 126),(R Z6328 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R Z7208 u75 75) u99 99),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z854 65),Z5283,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6518,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4391 u29 29) u93 93),(R Z7515 u99 99),(R (R Z4391 u29 29) u93 93),(R (R Z4391 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4938 u29 29) u90 90) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5406 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,(R Z6028 u55 55),Z2250,Z2250⟩,⟨Z3534,(R Z6796 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5065 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1579 u29 29),(R (R Z5532 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2535 121),(R (R Z6194 u28 28) u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3789,(R Z6972 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5194 u29 29) u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,(R Z5616 u127 127),Z1818,Z1818⟩,⟨(R u116 Z2911 116),Z6368,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4211,(R Z7287 u75 75),Z4211,Z4211⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5315 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5780,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6558 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R (R (R Z4420 u29 29) u93 93) u127 127),(R Z7581 u99 99),(R (R (R Z4420 u29 29) u93 93) u127 127),(R (R (R Z4420 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4960,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1222,Z5440,Z1222,Z1222⟩,⟨(R Z2289 u112 112),(R Z6062 u28 28),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3620,(R Z6840 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5086 u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1659,(R (R Z5551 u29 29) u93 93),Z1659,Z1659⟩,⟨Z2611,Z6238,Z2611,Z2611⟩,⟨Z3840,Z7055,Z3840,Z3840⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5222 u29 29) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1877,Z5655,Z1877,Z1877⟩,⟨(R u121 Z2956 121),Z6416,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4275 u90 90),(R (R Z7404 u80 80) u99 99),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5338 u29 29) u90 90) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),(R (R Z5813 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z6614,Z3341,Z3341⟩,⟨Z4531,(R (R Z7672 u55 55) u99 99),Z4531,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4698,(R Z7745 u28 28),(R u65 Z23 65)⟩,⟨Z1077,(R Z5361 u90 90),Z1077,Z1077⟩,⟨Z2186,(R Z5962 u75 75),Z2186,Z2186⟩,⟨Z3415,(R Z6708 u55 55),Z3415,Z3415⟩⟩,⟨⟨Z291,(R Z4987 u117 117),Z291,Z291⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6120,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3696,Z6888,Z3696,Z3696⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5117 u84 84),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1735,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1735,Z1735⟩,⟨(R u116 Z2706 116),(R Z6302 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3931,(R Z7134 u28 28),Z3931,Z3931⟩⟩,⟨⟨Z811,Z5252,Z811,Z811⟩,⟨Z1956,(R (R Z5704 u117 117) u127 127),Z1956,Z1956⟩,⟨(R u57 Z3032 57),Z6472,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4358,(R (R Z7470 u80 80) u99 99),Z4358,Z4358⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4922,Z7812,(R u1 Z40 1)⟩,⟨Z1118,(R Z5382 u90 90),Z1118,Z1118⟩,⟨(R Z2236 u99 99),Z5996,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3495,Z6771,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z320 71),Z5045,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5519 u29 29) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2453 u127 127),(R Z6166 u55 55),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3756,Z6928,Z3756,Z3756⟩⟩,⟨⟨Z606,(R Z5157 u84 84),Z606,Z606⟩,⟨Z1759,Z5599,Z1759,Z1759⟩,⟨(R u126 Z2816 126),(R Z6340 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4146 u84 84),(R Z7223 u75 75),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨Z868,Z5300,Z868,Z868⟩,⟨(R u7 Z1990 7),Z5744,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z3106 116),(R Z6530 u55 55),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4402 u29 29) u93 93),(R Z7527 u28 28),(R (R Z4402 u29 29) u93 93),(R (R Z4402 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z87,(R Z4942 u90 90),Z87,Z87⟩,⟨Z1191,(R (R Z5418 u29 29) u93 93),Z1191,Z1191⟩,⟨(R u48 Z2259 48),(R Z6036 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3548,Z6803,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5072 u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5537 u29 29) u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6202 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R Z6993 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u30 Z655 30),(R Z5198 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u40 Z1823 40),(R Z5621 u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z2940 57),Z6378,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4242,(R (R Z7300 u80 80) u99 99),Z4242,Z4242⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5325 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,(R Z5788 u127 127),Z2083,Z2083⟩,⟨Z3319,Z6570,Z3319,Z3319⟩,⟨Z4440,(R (R Z7590 u28 28) u99 99),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4968 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5450 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6074 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3641,(R Z6845 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z430 65),(R Z5093 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1675 1),(R (R Z5556 u29 29) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6252,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3860,Z7064,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5226 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,Z5663,Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z6424 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4290 u90 90),(R (R Z7416 u80 80) u99 99),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩,⟨⟨Z973,(R Z5342 u90 90),Z973,Z973⟩,⟨Z2138,Z5823,Z2138,Z2138⟩,⟨Z3355,(R Z6630 u99 99),Z3355,Z3355⟩,⟨Z4555,(R (R Z7690 u28 28) u99 99),Z4555,Z4555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33613 ok33613)
