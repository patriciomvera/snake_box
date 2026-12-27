import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785693300752428) (lf 57349) (lf 57349)) (node (lf 58827026571307) (lf 128657893703776) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 909804095509184524) (lf 6375989319) (lf 6375989319)) (lf 3195211)) (node (node (lf 1138699) (lf 954862083894837300) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 1130500273559961622) (lf 12550840499) (lf 12550840499)) (node (lf 1126020317460381850) (lf 1071957876451164182) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 100063074762763)) (node (node (lf 14161240211) (lf 100063075139638) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 1130512370872401982) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040935598) (lf 891809488611885104) (lf 16040935598) (lf 16040935598)) (lf 702645112269930520)) (node (node (lf 15100780697) (lf 1053954470104891464) (lf 15100780697) (lf 15100780697)) (node (lf 56629748359235) (lf 891787497708011528) (lf 56629748359235) (lf 56629748359235)) (lf 3318163) (lf 6641602571436743295004))) (node (node (node (lf 1335429) (lf 8634031084182186917932) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1053965465221365856) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 7969885229540465754124) (lf 62128917192777) (lf 62128917192777)) (lf 112159246352395)) (node (node (lf 112710479093893) (lf 1053941276368257076) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349513892) (lf 1130511268944838682) (lf 12349513892) (lf 12349513892)) (node (lf 17248821465) (lf 101165405175834) (lf 17248821465) (lf 17248821465)) (lf 981890277923356683)) (node (node (lf 819738705199775878) (lf 8633995063081749282874) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015844192430) (lf 1130534361910591562) (lf 105015844192430) (lf 105015844192430)) (node (lf 2023651) (lf 108863999836230) (lf 2023651) (lf 2023651)) (lf 7084369463003828371480)) (node (node (lf 6644129827) (lf 7517012040) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852101) (lf 1071957875511640072) (lf 48933703852101) (lf 48933703852101)) (lf 3244303) (lf 819740901605031964))) (node (node (node (lf 2483101701) (lf 1053936877919060012) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 1130507969201946632) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547348) (lf 882802288551657492) (lf 48384216547348) (lf 48384216547348)) (lf 954848892238331932)) (node (node (lf 1433745) (lf 864791191529979958) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 1130500274633703462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 531485236082262086) (lf 7969849213937586257956) (lf 531485236082262086) (lf 531485236082262086)) (lf 14630838362)) (node (node (lf 12416393353) (lf 1053944574500454458) (lf 12416393353) (lf 12416393353)) (node (lf 5570601027) (lf 101164196724744) (lf 5570601027) (lf 5570601027)) (node (lf 2023609) (lf 891817185193279550) (lf 2023609) (lf 2023609)) (lf 864774698184474648)) (node (node (lf 11611185285) (lf 8634058123372137234508) (lf 11611185285) (lf 11611185285)) (node (lf 129207314800843) (lf 999873890375827464) (lf 129207314800843) (lf 129207314800843)) (lf 3277083) (lf 981870488190664732))) (node (node (node (lf 188423) (lf 864790091213045812) (lf 188423) (lf 188423)) (node (lf 11216124835161333678124) (lf 137998105182220) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14564368537) (lf 972888576092618772) (lf 14564368537) (lf 14564368537)) (lf 864790088797028363)) (node (node (lf 1187981) (lf 954863184077553718) (lf 1187981) (lf 1187981)) (node (lf 1581241) (lf 138003608223786) (lf 1581241) (lf 1581241)) (node (lf 1126029664987136202) (lf 972868784883367974) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 1053965465221333003)) (node (node (lf 981870491076804746) (lf 12885721152) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530236715075) (lf 738665108498317320) (lf 55530236715075) (lf 55530236715075)) (lf 7919747166) (lf 954846690597830680)) (node (node (lf 11879637129) (lf 1008922871475208276) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 999876089398591500) (lf 112713566560397) (lf 112713566560397)) (lf 3211569) (lf 8264961094718503436332)))) (node (node (node (node (lf 548869) (lf 11543314476) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 917604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 792710505600253964) (lf 14966972619) (lf 14966972619)) (lf 3211601)) (node (node (lf 614411) (lf 123157382692916) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 1130512368188047382) (lf 12282388643) (lf 12282388643)) (node (lf 123160269373646) (lf 7305793441184017317910) (lf 123160269373646) (lf 123160269373646)) (lf 12483387450)) (node (node (lf 46731190542357) (lf 8043645209526441345082) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211743) (lf 1130534361105285182) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129856716849) (lf 891817192172601406) (lf 62129856716849) (lf 62129856716849)) (lf 94568200896536)) (node (node (lf 15101075609) (lf 116555078336584) (lf 15101075609) (lf 15101075609)) (node (lf 12027736546106405347334) (lf 7305703361494888349704) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3227913) (lf 6715425576528734748700))) (node (node (node (lf 1335431) (lf 11543543852) (lf 1335431) (lf 1335431)) (node (lf 129753983254668) (lf 7517028452) (lf 129753983254668) (lf 129753983254668)) (node (lf 101553901350691461298487312) (lf 855766396733407252) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 954846689523597323)) (node (node (lf 7526974222789667537028) (lf 8043618185729653817398) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65425170161703) (lf 1130525562596212762) (lf 65425170161703) (lf 65425170161703)) (node (lf 7181475939) (lf 828753601907441700) (lf 7181475939) (lf 7181475939)) (lf 589835)) (node (node (lf 100065692762246) (lf 954865382295502906) (lf 100065692762246) (lf 100065692762246)) (node (lf 532528) (lf 1130534363252768862) (lf 532528) (lf 532528)) (node (lf 2056403) (lf 111063023091786) (lf 2056403) (lf 2056403)) (lf 8043600154838469885976)) (node (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 855758701360300040) (lf 1663051) (lf 1663051)) (lf 3178773) (lf 8265006121918684200988))) (node (node (node (lf 4630618117) (lf 7084369478396991160372) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 1130522262853320712) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 108863999754260) (lf 119311307530437) (lf 119311307530437)) (lf 85771235917852)) (node (node (lf 1433735) (lf 100062269603894) (lf 1433735) (lf 1433735)) (node (lf 12953526455) (lf 1130514568285077542) (lf 12953526455) (lf 12953526455)) (node (lf 61030076604459) (lf 855785095410728998) (lf 61030076604459) (lf 61030076604459)) (lf 15033171979)) (node (node (lf 1269787) (lf 954868679756546112) (lf 1269787) (lf 1269787)) (node (lf 6644392003) (lf 972852292208459784) (lf 6644392003) (lf 6644392003)) (node (lf 140753998905528) (lf 1071961172301447230) (lf 140753998905528) (lf 140753998905528)) (lf 10201137176)) (node (node (lf 10846928735012479320070) (lf 1053954470105088076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478226456714) (lf 693631310173995020) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3195173) (lf 1053928081826037788))) (node (node (node (lf 1237127) (lf 954862082686779444) (lf 1237127) (lf 1237127)) (node (lf 12953460911) (lf 138000520839188) (lf 12953460911) (lf 12953460911)) (node (lf 52232909905995) (lf 6493992586751244533782) (lf 52232909905995) (lf 52232909905995)) (lf 954862082686615563)) (node (node (lf 1450129) (lf 12214648886) (lf 1450129) (lf 1450129)) (node (lf 34638576115755) (lf 1130512369932877872) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906480301) (lf 118759604551722) (lf 15906480301) (lf 15906480301)) (lf 7517011979)) (node (node (lf 15944730714125) (lf 8265123235300205346880) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 7453223270889304653832) (lf 55531042054213) (lf 55531042054213)) (lf 2105569) (lf 119856968712216)) (node (node (lf 1368201) (lf 1053958868151599188) (lf 1368201) (lf 1368201)) (node (lf 112713499443340) (lf 6493929530858903093260) (lf 112713499443340) (lf 112713499443340)) (lf 3350935) (lf 7084387488397454164012)))) (node (node (node (node (lf 548875) (lf 8043699245025388494892) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 1008926170144309338) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 891813890684928012) (lf 16040845519) (lf 16040845519)) (lf 3162479)) (node (node (lf 1155085) (lf 12080513076) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1130525562327777302) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967062734) (lf 972859988790345750) (lf 14967062734) (lf 14967062734)) (lf 1053944574500093959)) (node (node (lf 83418980732527781374738436) (lf 864793390553235514) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691405495) (lf 1130525565414785092) (lf 106115691405495) (lf 106115691405495)) (node (lf 7583957040) (lf 999903583229689918) (lf 7583957040) (lf 7583957040)) (lf 810731500642664472)) (node (node (lf 123158188490904) (lf 15033172040) (lf 123158188490904) (lf 123158188490904)) (node (lf 13356253318) (lf 8781442887394336833544) (lf 13356253318) (lf 13356253318)) (lf 3178765) (lf 98966515908636))) (node (node (node (lf 1597579) (lf 981879283478380588) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 137997836255240) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 101165404733460) (lf 14698586323) (lf 14698586323)) (lf 981868287690473483)) (node (node (lf 139275) (lf 837769593765707830) (lf 139275) (lf 139275)) (node (lf 101717107859607) (lf 1130500274499485732) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442787) (lf 828759099465662500) (lf 15772442787) (lf 15772442787)) (lf 1008918473160097803)) (node (node (lf 48929945346057) (lf 12483084346) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248559295) (lf 630578717441228808) (lf 17248559295) (lf 17248559295)) (node (lf 1728691) (lf 130854232637520) (lf 1728691) (lf 1728691)) (lf 7084387477402337886232)) (node (node (lf 55528894341157) (lf 8634031101774372962380) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 882780299124572168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3162391) (lf 954848890426392604))) (node (node (node (lf 11074084997) (lf 819754094939258932) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 1130493675819008012) (lf 1450033) (lf 1450033)) (node (lf 14497259716) (lf 122058139484180) (lf 14497259716) (lf 14497259716)) (lf 918828887084204043)) (node (node (lf 1187857) (lf 8043699250522946633782) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 138000520839210) (lf 1515703) (lf 1515703)) (node (lf 60480320782378) (lf 101166210482214) (lf 60480320782378) (lf 60480320782378)) (lf 1138790)) (node (node (lf 85232590831888008332066826) (lf 112163071557696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 7010438362724686807048) (lf 15235326147) (lf 15235326147)) (node (lf 2105595) (lf 7969885260326791331908) (lf 2105595) (lf 2105595)) (lf 83570400493592)) (node (node (lf 12282290339) (lf 123159530176596) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 792710503452540940) (lf 44535388921925) (lf 44535388921925)) (lf 3260711) (lf 8043591158634331406380))) (node (node (node (lf 40133852209157) (lf 7822338320538517733428) (lf 40133852209157) (lf 40133852209157)) (node (lf 864788446912544912) (lf 138002265882644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51683154083866) (lf 828759098526138390) (lf 51683154083866) (lf 51683154083866)) (lf 1053941275965161483)) (node (node (lf 5570207763) (lf 981884781170737206) (lf 5570207763) (lf 5570207763)) (node (lf 34088820293674) (lf 1130534360165761072) (lf 34088820293674) (lf 34088820293674)) (node (lf 7584211051) (lf 855785096081817648) (lf 7584211051) (lf 7584211051)) (lf 6346382606463792283672)) (node (node (lf 10537353356) (lf 1053947873035321408) (lf 10537353356) (lf 10537353356)) (node (lf 117111747289283) (lf 828753600028393480) (lf 117111747289283) (lf 117111747289283)) (lf 3187075) (lf 128653061865496)) (node (node (lf 12416491657) (lf 1053958868554301524) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 828747003226963980) (lf 1695823) (lf 1695823)) (lf 3342661) (lf 8043618180232095678508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043735273822407524396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26391299309580) (lf 119854284439642) (lf 26391299309580) (lf 26391299309580)) (node (lf 62127843434569) (lf 999900281742016524) (lf 62127843434569) (lf 62127843434569)) (lf 3187075)) (node (node (lf 81000834017446539126980612) (lf 1008905280094470196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557064724) (lf 137999044395034) (lf 3557064724) (lf 3557064724)) (node (lf 6510329936) (lf 855785094605422618) (lf 6510329936) (lf 6510329936)) (lf 102262098051083)) (node (node (lf 10256632912558071889926) (lf 102261427077178) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864796144299327662) (lf 1130525565549002822) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 811059) (lf 972885284000301124) (lf 811059) (lf 811059)) (lf 810731502521712664)) (node (node (lf 2617548835) (lf 917576) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 909828288926007304) (lf 40136939708425) (lf 40136939708425)) (lf 3293453) (lf 7822239228152575868956))) (node (node (node (lf 7158066364012550996100) (lf 1008900881242652716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 1130494775062216712) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 91264834125844) (lf 981901281160872082) (lf 981901281160872082)) (lf 837755296490422283)) (node (node (lf 385055) (lf 8043645207327418089526) (lf 385055) (lf 385055)) (node (lf 7010591510958326464662) (lf 1130514568150859812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 55531914428452) (lf 101166076264484) (lf 55531914428452) (lf 55531914428452)) (lf 14228185172)) (node (node (lf 14563877015) (lf 981886980865081402) (lf 14563877015) (lf 14563877015)) (node (lf 1153027620231119024) (lf 7453115184498247565320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 974903) (lf 7305793463174249873470) (lf 974903) (lf 974903)) (lf 7822284261949826400280)) (node (node (lf 10773348923200854310916) (lf 13691027532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509478091) (lf 7969885227341442498568) (lf 129206509478091) (lf 129206509478091)) (lf 3293463) (lf 10469818396))) (node (node (node (lf 13221798021) (lf 8043618184630142189620) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 138001058463756) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972287513) (lf 107757508788244) (lf 48933972287513) (lf 48933972287513)) (lf 94567328956460)) (node (node (lf 3288473609) (lf 8265096208204882935862) (lf 3288473609) (lf 3288473609)) (node (lf 12953526453) (lf 138001997414442) (lf 12953526453) (lf 12953526453)) (node (lf 130307900334283) (lf 7969849215037097885734) (lf 130307900334283) (lf 130307900334283)) (lf 1053962166686400519)) (node (node (lf 120407060603027) (lf 8265096213702441074752) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 7969669054559328321544) (lf 14161633475) (lf 14161633475)) (node (lf 7986864223) (lf 8191327255104513048646) (lf 7986864223) (lf 7986864223)) (lf 918817893713018904)) (node (node (lf 12416508069) (lf 14227996756) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099844) (lf 891789696731086860) (lf 43985633099844) (lf 43985633099844)) (lf 3195179) (lf 7084369473998944649260))) (node (node (node (lf 9740205143286557491204) (lf 918833287546896436) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3557187603) (lf 1130488178931875862) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 909828289865531414) (lf 122610245001371) (lf 122610245001371)) (lf 981884780365135883)) (node (node (lf 10403111059) (lf 8634085132875273601078) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 16845832272) (lf 105015911276699) (lf 105015911276699)) (node (lf 7449960527) (lf 999900284157935664) (lf 7449960527) (lf 7449960527)) (lf 85772107743256)) (node (node (lf 4228112407) (lf 954875276826345544) (lf 4228112407) (lf 4228112407)) (node (lf 112163408068740) (lf 747672310303211528) (lf 112163408068740) (lf 112163408068740)) (lf 3252619) (lf 1008889886931681304)) (node (node (lf 1515697) (lf 128657491050586) (lf 1515697) (lf 1515697)) (node (lf 7449747535) (lf 7969741114352389636108) (lf 7449747535) (lf 7449747535)) (lf 3260743) (lf 864785691287486508))))) (node (node (node (node (node (lf 90117) (lf 8633941012189639344172) (lf 90117) (lf 90117)) (node (lf 58826892337187) (lf 15033303136) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731143) (lf 999876089398771724) (lf 7449731143) (lf 7449731143)) (lf 3244363)) (node (node (lf 106507) (lf 8634031088580233429044) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 138001058545686) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 7231979443291280621590) (lf 1826911) (lf 1826911)) (lf 864793387331960843)) (node (node (lf 945853788618670227) (lf 1053942375477198902) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564735) (lf 1130514569895690302) (lf 1564735) (lf 1564735)) (node (lf 131407344681134) (lf 7969885249331675054128) (lf 131407344681134) (lf 131407344681134)) (lf 6641602569237720039448)) (node (node (lf 12953297041) (lf 112157702848584) (lf 12953297041) (lf 12953297041)) (node (lf 56630151028807) (lf 828759097586614280) (lf 56630151028807) (lf 56630151028807)) (lf 3350935) (lf 7822194192156302082076))) (node (node (node (lf 1597573) (lf 954857686519414828) (lf 1597573) (lf 1597573)) (node (lf 96768634421388) (lf 123152819322976) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750363153) (lf 972854491232206860) (lf 53331750363153) (lf 53331750363153)) (lf 1105931)) (node (node (lf 112711552835717) (lf 837769591081353270) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 1130512368456482842) (lf 1499191) (lf 1499191)) (node (lf 140752589668568) (lf 972878684917268506) (lf 140752589668568) (lf 140752589668568)) (lf 1008911876090232843)) (node (node (lf 83573018345606) (lf 918836586081779770) (lf 83573018345606) (lf 83573018345606)) (node (lf 1581121) (lf 138003608223824) (lf 1581121) (lf 1581121)) (node (lf 2023635) (lf 972886383511928902) (lf 2023635) (lf 2023635)) (lf 819738699897421848)) (node (node (lf 12013838499) (lf 128649974825032) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 7231979435594699227144) (lf 44535120437257) (lf 44535120437257)) (lf 3260687) (lf 837755300114546716))) (node (node (node (lf 4630585349) (lf 94565517017132) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 1130512367248523272) (lf 11879702695) (lf 11879702695)) (node (lf 396363501956268052) (lf 96762392346644) (lf 396363501956268052) (lf 396363501956268052)) (lf 10470088732)) (node (node (lf 1695889) (lf 954863182198407222) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 138001058676774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 531485236082262054) (lf 7969876235535350530084) (lf 531485236082262054) (lf 531485236082262054)) (lf 14630469643)) (node (node (lf 14563877001) (lf 102262098411578) (lf 14563877001) (lf 14563877001)) (node (lf 5033746499) (lf 855758700151996424) (lf 5033746499) (lf 5033746499)) (node (lf 2105561) (lf 7969885257028256448574) (lf 2105561) (lf 2105561)) (lf 864774698855563288)) (node (node (lf 12148056197) (lf 981896876469731404) (lf 12148056197) (lf 12148056197)) (node (lf 129207314768067) (lf 8191327221019652587528) (lf 129207314768067) (lf 129207314768067)) (lf 3293467) (lf 1008892085283848220))) (node (node (node (lf 319495) (lf 8633941016587685855284) (lf 319495) (lf 319495)) (node (lf 11216124826914795126800) (lf 1130525561656688652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272217) (lf 118753162035220) (lf 15101272217) (lf 15101272217)) (lf 98960878764043)) (node (node (lf 11879456909) (lf 119858981978166) (lf 11879456909) (lf 11879456909)) (node (lf 12953526425) (lf 138004682096682) (lf 12953526425) (lf 12953526425)) (node (lf 1126030764498763978) (lf 101166881308714) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 123154362925152)) (node (node (lf 981886983818403978) (lf 12885737536) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 55530505150531) (lf 6493992579054663139336) (lf 55530505150531) (lf 55530505150531)) (lf 7919747134) (lf 954846690732048408)) (node (node (lf 1450151) (lf 1008922871609426004) (lf 1450151) (lf 1450151)) (node (lf 130305886871693) (lf 1071933684510261260) (lf 130305886871693) (lf 130305886871693)) (lf 3244337) (lf 819749696892747820)))) (node (node (node (node (lf 286727) (lf 1053936877918814252) (lf 286727) (lf 286727)) (node (lf 90068884532267570048622602) (lf 15704342630) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 7969786150348663422988) (lf 16040714443) (lf 16040714443)) (lf 3244369)) (node (node (lf 1155211) (lf 12080414772) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 1130514567211335702) (lf 12282388627) (lf 12282388627)) (node (lf 15034212570) (lf 891795194960723990) (lf 15034212570) (lf 15034212570)) (lf 981886979388424203)) (node (node (lf 46732801155093) (lf 864793389747929146) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592311) (lf 1130512371275055172) (lf 4362592311) (lf 4362592311)) (node (lf 7584202832) (lf 909831590682116158) (lf 7584202832) (lf 7584202832)) (lf 774702705636900888)) (node (node (lf 15101075601) (lf 1053958868151468104) (lf 15101075601) (lf 15101075601)) (node (lf 12027736546106338197510) (lf 7453277314084833198088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3260681) (lf 7084360458003596869660))) (node (node (node (lf 1597575) (lf 11543560236) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 128650377511012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298454544) (lf 891795194289242132) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 954846693215076376)) (node (node (lf 7527046280383705464964) (lf 837769592960401462) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 531458844581576742) (lf 1130534358689366042) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6778806339) (lf 101166075953188) (lf 6778806339) (lf 6778806339)) (lf 1138760)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (node (lf 106115691389105) (lf 630578715964833800) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056371) (lf 972888582535184458) (lf 2056371) (lf 2056371)) (lf 819738701776470040)) (node (node (lf 1017911383462019235) (lf 8043735291414593568844) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 58829979623499) (lf 7969849198544423469064) (lf 58829979623499) (lf 58829979623499)) (lf 3195157) (lf 8043735265026314502172))) (node (node (node (lf 2483200005) (lf 7822239241346715402292) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 1130525561388253192) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708356) (lf 111063023042580) (lf 118761551708356) (lf 118761551708356)) (lf 1053928081825431563)) (node (node (lf 1695879) (lf 1053942375476953142) (lf 1695879) (lf 1695879)) (node (lf 106115288719513) (lf 137999850012710) (lf 106115288719513) (lf 106115288719513)) (node (lf 58830516477995) (lf 882806693175001126) (lf 58830516477995) (lf 58830516477995)) (lf 15033524320)) (node (node (lf 50031738724379) (lf 12885491776) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1071931485487005704) (lf 13356277955) (lf 13356277955)) (node (lf 2056427) (lf 8781623061066245931070) (lf 2056427) (lf 2056427)) (lf 1008889885857742872)) (node (node (lf 10847144907794593103878) (lf 112157703045196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058123378647646346) (lf 738667307118788620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3162407) (lf 85769423994908))) (node (node (node (lf 1368199) (lf 12080185396) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 16845832212) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 828752501456273430) (lf 52232909840411) (lf 52232909840411)) (lf 954862086377865268)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 1130514568956166192) (lf 34638576115739) (lf 34638576115739)) (node (lf 130307833036972) (lf 122058139484202) (lf 130307833036972) (lf 130307833036972)) (lf 128649974824971)) (node (node (lf 1946370060) (lf 8634058116775067467840) (lf 1946370060) (lf 1946370060)) (node (lf 55531042086981) (lf 7969732104954111623176) (lf 55531042086981) (lf 55531042086981)) (lf 2105537) (lf 123155503644696)) (node (node (lf 12416589989) (lf 116555749556308) (lf 12416589989) (lf 12416589989)) (node (lf 129756131049612) (lf 828744804203675660) (lf 129756131049612) (lf 129756131049612)) (lf 3195205) (lf 837764093523214380)))) (node (node (node (node (lf 286739) (lf 8265060173910305767468) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 1008926170815397978) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998051014) (lf 909828289194442764) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3244399)) (node (node (lf 42334217805837) (lf 981883681524891700) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1130534358420930582) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 828753601236353050) (lf 1843297) (lf 1843297)) (lf 1053944576446644282)) (node (node (lf 30238650343447) (lf 918836583665827898) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405487) (lf 1130534361507938372) (lf 106115691405487) (lf 106115691405487)) (node (lf 974947) (lf 891820490707484740) (lf 974947) (lf 974947)) (lf 7527082313574408159256)) (node (node (lf 123158188490896) (lf 819272) (lf 123158188490896) (lf 123158188490896)) (node (lf 13826056326) (lf 855785093397463048) (lf 13826056326) (lf 13826056326)) (lf 3195149) (lf 810733701544968220))) (node (node (node (lf 1335443) (lf 981879283612598316) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 1130485978969063432) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 101166075904020) (lf 14295916739) (lf 14295916739)) (lf 774704900767711243)) (node (node (lf 253969) (lf 864791188845625398) (lf 253969) (lf 253969)) (node (lf 105015642841255) (lf 138001058660388) (lf 105015642841255) (lf 105015642841255)) (node (lf 128658095751330) (lf 855785095276511268) (lf 128658095751330) (lf 128658095751330)) (lf 112156897542155)) (node (node (lf 48929945329673) (lf 8265123232001670463546) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526449) (lf 6493884492663606050824) (lf 12953526449) (lf 12953526449)) (node (lf 1126035161941164210) (lf 999917876880851032) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 837753098406936600)) (node (node (lf 55528357404677) (lf 954875278705459276) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291179273090748661770) (lf 7969876220142187741192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3211543) (lf 119857237147676))) (node (node (node (lf 13221568645) (lf 8633895980591412068404) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 1130494775330652172) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 130854232637460) (lf 1777753) (lf 1777753)) (lf 11543830572)) (node (node (lf 1140957193) (lf 918834386253217846) (lf 1140957193) (lf 1140957193)) (node (lf 12416639129) (lf 16845832234) (lf 12416639129) (lf 12416639129)) (node (lf 58830449360938) (lf 972878685722574886) (lf 58830449360938) (lf 58830449360938)) (lf 15704612970)) (node (node (lf 85232590957989897477251082) (lf 918839883811356736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 7305586267904576503816) (lf 13624729795) (lf 13624729795)) (node (lf 2056429) (lf 972885277557784644) (lf 2056429) (lf 2056429)) (lf 7822338305145354944536)) (node (node (lf 12282355879) (lf 14227898452) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 101164465160204) (lf 44535388921869) (lf 44535388921869)) (lf 3309863) (lf 810742497772208172))) (node (node (node (lf 9739988966106397196292) (lf 112162266251316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 16844980244) (lf 1466419) (lf 1466419)) (node (lf 51683154018330) (lf 855785094336987158) (lf 51683154018330) (lf 51683154018330)) (lf 98963563118603)) (node (node (lf 1812127763) (lf 8634058111277509328950) (lf 1812127763) (lf 1812127763)) (node (lf 34088820293658) (lf 138001461477438) (lf 34088820293658) (lf 34088820293658)) (node (lf 7584211047) (lf 891813893100847152) (lf 7584211047) (lf 7584211047)) (lf 6715317487938654404632)) (node (node (lf 2080595991) (lf 105560633278528) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 7231871349203642138632) (lf 117111747289221) (lf 117111747289221)) (lf 3195139) (lf 10201464856)) (node (node (lf 1515685) (lf 123159932829786) (lf 1515685) (lf 1515685)) (node (lf 5436465227) (lf 828752500785184780) (lf 5436465227) (lf 5436465227)) (lf 3162439) (lf 837764095536480300)))) (node (node (node (node (lf 1106053) (lf 8265096202707324796972) (lf 1106053) (lf 1106053)) (node (lf 24741830492172) (lf 1053962166686498906) (lf 24741830492172) (lf 24741830492172)) (node (lf 53331750395977) (lf 1071957875780075532) (lf 53331750395977) (lf 53331750395977)) (lf 3219847)) (node (node (lf 81000834017453136196747268) (lf 98962892423220) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101167217918116) (lf 1130500273828397082) (lf 101167217918116) (lf 101167217918116)) (node (lf 6510280784) (lf 882806692369694746) (lf 6510280784) (lf 6510280784)) (lf 918839882200645643)) (node (node (lf 10256632915856673923078) (lf 7822338323837052616762) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105565935583414) (lf 1130534361642156102) (lf 105565935583414) (lf 105565935583414)) (node (lf 679987) (lf 999906881764573252) (lf 679987) (lf 679987)) (lf 810731502655930392)) (node (node (lf 2885984291) (lf 119853479051336) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 101164197216264) (lf 48933703852103) (lf 48933703852103)) (lf 3326221) (lf 100066027552796))) (node (node (node (lf 1089541) (lf 1008900881376870444) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 137997836435464) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 12348375060) (lf 1744981) (lf 1744981)) (lf 864776894657298443)) (node (node (lf 81605370723245044590002182) (lf 864791190724673590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 137999715794980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778552356) (lf 972878685588357156) (lf 6778552356) (lf 6778552356)) (lf 14228217940)) (node (node (lf 101715094462601) (lf 1008908577824047162) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 630578719991365640) (lf 1597507) (lf 1597507)) (node (lf 7986798647) (lf 882809985938522174) (lf 7986798647) (lf 7986798647)) (lf 105563317338136)) (node (node (lf 11611185315) (lf 13691043916) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 8191246156226359771144) (lf 120410282221763) (lf 120410282221763)) (lf 3326231) (lf 128653330300956))) (node (node (node (lf 882795696314450053) (lf 837768493448773684) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 62125695672337) (lf 1130507969470382092) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287234073) (lf 972885277557686292) (lf 53332287234073) (lf 53332287234073)) (lf 1053936877918584843)) (node (node (lf 5435957257) (lf 954863183272247350) (lf 5435957257) (lf 5435957257)) (node (lf 12416622745) (lf 138002265882666) (lf 12416622745) (lf 12416622745)) (node (lf 9224444023324234498250) (lf 7969876236634862157862) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 119854284357643)) (node (node (lf 120409073885339) (lf 954868680830386240) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 8781325793804024987656) (lf 15235375299) (lf 15235375299)) (node (lf 7986864191) (lf 8781623065464292442182) (lf 7986864191) (lf 7986864191)) (lf 918817894384107544)) (node (node (lf 11208532105) (lf 981901273845153876) (lf 11208532105) (lf 11208532105)) (node (lf 43985633099788) (lf 909804095509004300) (lf 43985633099788) (lf 43985633099788)) (lf 3244331) (lf 7527091331768779194412))) (node (node (node (lf 9740205143287027277830) (lf 116560312827956) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959873587) (lf 1130493676490096662) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 101165136740374) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1008906381149601846)) (node (node (lf 12013723795) (lf 1008906379606097974) (lf 12013723795) (lf 12013723795)) (node (lf 137451705688242) (lf 138003608961118) (lf 137451705688242) (lf 137451705688242)) (node (lf 7449927759) (lf 1071957878195994672) (lf 7449927759) (lf 7449927759)) (lf 8043483061248158040088)) (node (node (lf 6375596055) (lf 13690830920) (lf 6375596055) (lf 6375596055)) (node (lf 116561454579844) (lf 7969741112153366380552) (lf 116561454579844) (lf 116561454579844)) (lf 3260675) (lf 83569729634328)) (node (node (lf 1450121) (lf 14630649946) (lf 1450121) (lf 1450121)) (node (lf 5302214727) (lf 101164465340428) (lf 5302214727) (lf 5302214727)) (lf 3293511) (lf 105564659515436))))) (node (node (node (node (node (lf 155653) (lf 864785693971841068) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 835684) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1071933684510441484) (lf 7449862223) (lf 7449862223)) (lf 3342667)) (node (node (lf 221195) (lf 954862084565925940) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 1130507970141470742) (lf 12148170899) (lf 12148170899)) (node (lf 6510338139) (lf 7969849206241004863510) (lf 6510338139) (lf 6510338139)) (lf 918836583665713163)) (node (node (lf 29139004465171) (lf 864793387868880954) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 138001460625470) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040706222) (lf 972874282441506864) (lf 16040706222) (lf 16040706222)) (lf 7527046284777389129752)) (node (node (lf 15100780689) (lf 14227767368) (lf 15100780689) (lf 15100780689)) (node (lf 12027628456416746422278) (lf 7010555456314998652936) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3178761) (lf 94568469331996))) (node (node (node (lf 1138823) (lf 119858310889516) (lf 1138823) (lf 1138823)) (node (lf 129754184655012) (lf 1053965465221382240) (lf 129754184655012) (lf 129754184655012)) (node (lf 101553310987325458780586000) (lf 8781623033578455236620) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 702645114081869848)) (node (node (lf 112711552966797) (lf 7527109351664846848054) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 1130514567479771162) (lf 34638307680295) (lf 34638307680295)) (node (lf 1859683) (lf 999900282681540634) (lf 1859683) (lf 1859683)) (lf 105560632983563)) (node (node (lf 819738705199775878) (lf 116560715481146) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362584112) (lf 138004682096720) (lf 4362584112) (lf 4362584112)) (node (lf 2023603) (lf 999907981276201030) (lf 2023603) (lf 2023603)) (lf 7822239225953552613400)) (node (node (lf 15235063971) (lf 7517028424) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 7305766411889671651336) (lf 48933166948361) (lf 48933166948361)) (lf 3293455) (lf 7822284264148849655836))) (node (node (node (lf 1409392645) (lf 1053936878321745964) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 1130514566271811592) (lf 12819243183) (lf 12819243183)) (node (lf 46734747664404) (lf 104465953177620) (lf 46734747664404) (lf 46734747664404)) (lf 10470121500)) (node (node (lf 1433739) (lf 12214403126) (lf 1433739) (lf 1433739)) (node (lf 106115288719541) (lf 1130507971215212582) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925227) (lf 101166210170918) (lf 1925227) (lf 1925227)) (lf 14630871130)) (node (node (lf 14564139161) (lf 1053944574903140410) (lf 14564139161) (lf 14564139161)) (node (lf 5570617411) (lf 891787497707831304) (lf 5570617411) (lf 5570617411)) (node (lf 2105529) (lf 8781541996272953114686) (lf 2105529) (lf 2105529)) (lf 918817891968155672)) (node (node (lf 810742502000967812) (lf 1008918473428697164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8043708269824413548682) (lf 8781623031379431981064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326235) (lf 1008892085954936860))) (node (node (node (lf 581639) (lf 864790092018352180) (lf 581639) (lf 581639)) (node (lf 11216124835161333678096) (lf 1130534357749841932) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123159866671256) (lf 828747003898052630) (lf 123159866671256) (lf 123159866671256)) (lf 918833285130780683)) (node (node (lf 1187977) (lf 123157516910646) (lf 1187977) (lf 1187977)) (node (lf 1515673) (lf 138001058758704) (lf 1515673) (lf 1515673)) (node (lf 15906726093) (lf 108863999754282) (lf 15906726093) (lf 15906726093)) (lf 123152819290123)) (node (node (lf 981886983751221386) (lf 128655746220096) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 46734412161093) (lf 828752500516749320) (lf 46734412161093) (lf 46734412161093)) (lf 7919616062) (lf 8634031073187070640152)) (node (node (lf 12416508041) (lf 8634085149367948017748) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 6051207673089068548108) (lf 130305886822541) (lf 130305886822541)) (lf 3309873) (lf 8633895976193365557292)))) (node (node (node (node (lf 155659) (lf 7822338316140471222316) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 917606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 855785093665898508) (lf 14966972615) (lf 14966972615)) (lf 3342673)) (node (node (lf 1269899) (lf 12080431156) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 137998776270870) (lf 12550824099) (lf 12550824099)) (node (lf 123160269373646) (lf 7969885235038023893014) (lf 123160269373646) (lf 123160269373646)) (lf 981886982677020730)) (node (node (lf 46732801187861) (lf 864793389882146874) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 138001863278660) (lf 4228341815) (lf 4228341815)) (node (lf 7584202800) (lf 104465953325118) (lf 7584202800) (lf 7584202800)) (lf 774702706307989528)) (node (node (lf 105563586494608) (lf 116555749425224) (lf 105563586494608) (lf 105563586494608)) (node (lf 113263053914246) (lf 792708306576998408) (lf 113263053914246) (lf 113263053914246)) (lf 3293449) (lf 810733699665920028))) (node (node (node (lf 1204363) (lf 128654404042796) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 128650377511014) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 909809593067159572) (lf 1728595) (lf 1728595)) (lf 10201653272)) (node (node (lf 7527046286980976582794) (lf 837769593094619190) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091751) (lf 1130494776941264932) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 891802890870800420) (lf 7181492323) (lf 7181492323)) (lf 13691347020)) (node (node (lf 13745439023113) (lf 123157785346106) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575609) (lf 6051162634893771505672) (lf 12953575609) (lf 12953575609)) (node (lf 1859795) (lf 118759604551760) (lf 1859795) (lf 1859795)) (lf 819738701910687768)) (node (node (lf 1351717) (lf 954875277900152908) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8781505937789120135176) (lf 58829979639883) (lf 58829979639883)) (lf 3227925) (lf 954848889621086236))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 1130534357481406472) (lf 16040583343) (lf 16040583343)) (node (lf 14497259730) (lf 12348686356) (lf 14497259730) (lf 14497259730)) (lf 85769423388683)) (node (node (lf 1695919) (lf 7822338321638029361206) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 1130525563401519142) (lf 12953526455) (lf 12953526455)) (node (lf 60480320979018) (lf 891813892429758502) (lf 60480320979018) (lf 60480320979018)) (lf 819211)) (node (node (lf 50031738740763) (lf 105559827742784) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 6493929528659879837704) (lf 13624713411) (lf 13624713411)) (node (lf 2056411) (lf 8781650082664010203198) (lf 2056411) (lf 2056411)) (lf 83569595187224)) (node (node (lf 10847144912193109417990) (lf 1053954470105104460) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 747674506507747340) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3211559) (lf 7527082324569524437036))) (node (node (node (lf 1630343) (lf 981883680853655604) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 138001460477972) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 828753600967917590) (lf 50033349713947) (lf 50033349713947)) (lf 12080701492)) (node (node (lf 1543675923) (lf 12214730806) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 138000521101360) (lf 34638576050203) (lf 34638576050203)) (node (lf 1957999) (lf 130854232637482) (lf 1957999) (lf 1957999)) (lf 128650377510919)) (node (node (lf 15944663597068) (lf 981890279399964736) (lf 15944663597068) (lf 15944663597068)) (node (lf 97926090784102505085681668) (lf 747672307753074696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 17248821441) (lf 10201366552)) (node (node (lf 11879620745) (lf 1053958868151615572) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 7010438364923710062604) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227973) (lf 7527109346167288709164)))) (node (node (node (node (lf 548883) (lf 918828888695078956) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 119853613351002) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 101164465651724) (lf 44535523156041) (lf 44535523156041)) (lf 3285391)) (node (node (lf 80999653353768227677749252) (lf 981883681659109428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557179428) (lf 1130493676758532122) (lf 3557179428) (lf 3557179428)) (node (lf 53332622901328) (lf 101165404864538) (lf 53332622901328) (lf 53332622901328)) (lf 1053944574500093963)) (node (node (lf 84022336846697872777953286) (lf 12482838586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372719) (lf 1130514570432561222) (lf 106115691372719) (lf 106115691372719)) (node (lf 974931) (lf 909834889216999492) (lf 974931) (lf 974931)) (lf 7822230218754297856024)) (node (node (lf 123158188458128) (lf 835656) (lf 123158188458128) (lf 123158188458128)) (node (lf 44535120453701) (lf 882806691161735176) (lf 44535120453701) (lf 44535120453701)) (lf 3244301) (lf 810733701679185948))) (node (node (node (lf 1597587) (lf 8634058105779951190060) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 1130488177992351752) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 882795691481792532) (lf 14295916691) (lf 14295916691)) (lf 810733698323546123)) (node (node (lf 253963) (lf 7527136373262611120182) (lf 253963) (lf 253963)) (node (lf 100617327796375) (lf 1130507971080994852) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778798148) (lf 882806693040783396) (lf 6778798148) (lf 6778798148)) (lf 1053954470104891403)) (node (node (lf 10268893321) (lf 981886980193992762) (lf 10268893321) (lf 10268893321)) (node (lf 17248559289) (lf 828739306377019400) (lf 17248559289) (lf 17248559289)) (node (lf 2023543) (lf 1071975470918910040) (lf 2023543) (lf 2023543)) (lf 102264782405656)) (node (node (lf 55528894275589) (lf 119860458373196) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 7453376393276635529224) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3227927) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 819754095744565300) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446959) (lf 137998104870924) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 104458973855764) (lf 53332287332425) (lf 53332287332425)) (lf 11543863340)) (node (node (lf 3288473613) (lf 918834387058524214) (lf 3288473613) (lf 3288473613)) (node (lf 12953526453) (lf 138001460477994) (lf 12953526453) (lf 12953526453)) (node (lf 131407546245347) (lf 999900283486847014) (lf 131407546245347) (lf 131407546245347)) (lf 1106032)) (node (node (lf 85232590957989897410068490) (lf 918839884616663104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 7453160220494521352200) (lf 14161600707) (lf 14161600707)) (node (lf 2105581) (lf 972886377069412422) (lf 2105581) (lf 2105581)) (lf 8265060162915189489688)) (node (node (lf 819750800901554310) (lf 14227914836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 855760899175251980) (lf 42336231399437) (lf 42336231399437)) (lf 3326247) (lf 810742498443296812))) (node (node (node (lf 79791760533807327459983364) (lf 918833286741590068) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 138003608223764) (lf 3691421747) (lf 3691421747)) (node (lf 50033282596890) (lf 882806692101259286) (lf 50033282596890) (lf 50033282596890)) (lf 12214919222)) (node (node (lf 3422773267) (lf 981884781841825846) (lf 3422773267) (lf 3422773267)) (node (lf 34088820228122) (lf 138001998348358) (lf 34088820228122) (lf 34088820228122)) (node (lf 62129856897071) (lf 101166881570864) (lf 62129856897071) (lf 62129856897071)) (lf 7084252369413516525592)) (node (node (lf 4228112411) (lf 1053947873035337792) (lf 4228112411) (lf 4228112411)) (node (lf 116561924366530) (lf 7305658325498614562824) (lf 116561924366530) (lf 116561924366530)) (lf 3219847) (lf 981868288362102808)) (node (node (lf 1351817) (lf 14630551642) (lf 1351817) (lf 1351817)) (node (lf 5436465223) (lf 747674506776330252) (lf 5436465223) (lf 5436465223)) (lf 3211591) (lf 8633913990591875072044)))) (node (node (node (node (lf 1138821) (lf 954857685714108460) (lf 1138821) (lf 1138821)) (node (lf 26391299260428) (lf 119854284456026) (lf 26391299260428) (lf 26391299260428)) (node (lf 62127843418185) (lf 8781505939988143390732) (lf 62127843418185) (lf 62127843418185)) (lf 83571943604235)) (node (node (lf 95118293082253) (lf 98963563511860) (lf 95118293082253) (lf 95118293082253)) (node (lf 12349513906) (lf 138001058578458) (lf 12349513906) (lf 12349513906)) (node (lf 15101321433) (lf 891813891624452122) (lf 15101321433) (lf 15101321433)) (lf 12886007872)) (node (node (lf 10256632915856606773254) (lf 8043699252721969889338) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935583406) (lf 138002265931850) (lf 105565935583406) (lf 105565935583406)) (node (lf 64877763379250) (lf 1071964475802632260) (lf 64877763379250) (lf 64877763379250)) (lf 810731503327019032)) (node (node (lf 2886000675) (lf 6845923400) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 972878683709308936) (lf 44535120453641) (lf 44535120453641)) (lf 3162383) (lf 8043600157037493141532))) (node (node (node (lf 872488965) (lf 1008900882047959084) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 1130500272620437512) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 107756703268884) (lf 48933972254741) (lf 48933972254741)) (lf 918820090991050763)) (node (node (lf 1187979) (lf 864791190858891318) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 1130534359360454692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65428391780423) (lf 999900283352629284) (lf 65428391780423) (lf 65428391780423)) (lf 1008922871206674439)) (node (node (lf 119307280507017) (lf 8634085135074296856634) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 7969624018563054534664) (lf 4765294659) (lf 4765294659)) (node (lf 2023607) (lf 7969876249829001691198) (lf 2023607) (lf 2023607)) (lf 8043645190834743672856)) (node (node (lf 12148056227) (lf 128656551526476) (lf 12148056227) (lf 12148056227)) (node (lf 129206375243971) (lf 7969903241739952013320) (lf 129206375243971) (lf 129206375243971)) (lf 3195163) (lf 10469900316))) (node (node (node (lf 1105927) (lf 7822284277342989189172) (lf 1105927) (lf 1105927)) (node (lf 62126769446929) (lf 1130512367516958732) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272277) (lf 108857020432404) (lf 15101272277) (lf 15101272277)) (lf 1053936880133685292)) (node (node (lf 5436219409) (lf 954863183406465078) (lf 5436219409) (lf 5436219409)) (node (lf 1515701) (lf 16844980266) (lf 1515701) (lf 1515701)) (node (lf 1126030764565946594) (lf 891803991053746214) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 119856096477274)) (node (node (lf 120409073868947) (lf 119859653066816) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 828747002958528520) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7986733119) (lf 999917870841004112) (lf 7986733119) (lf 7986733119)) (lf 116558433779736)) (node (node (lf 1368229) (lf 8634058127770183745620) (lf 1368229) (lf 1368229)) (node (lf 42336164282380) (lf 76971182817292) (lf 42336164282380) (lf 42336164282380)) (lf 3309867) (lf 100067101294636))) (node (node (node (lf 10268778629) (lf 8265096207105371308084) (lf 10268778629) (lf 10268778629)) (node (lf 3959840787) (lf 1130494776001740822) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868826) (lf 972878684648833046) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1008906378532012043)) (node (node (lf 14161207443) (lf 100062404050998) (lf 14161207443) (lf 14161207443)) (node (lf 137451705688218) (lf 138004682702958) (lf 137451705688218) (lf 137451705688218)) (node (lf 110620845065368920025317422) (lf 7969849220534656024624) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 702645111464624152)) (node (node (lf 6375858207) (lf 112156897542216) (lf 6375858207) (lf 6375858207)) (node (lf 116561924366468) (lf 792708304429465608) (lf 116561924366468) (lf 116561924366468)) (lf 3285391) (lf 1053925882802765848)) (node (node (lf 1515657) (lf 15033204832) (lf 1515657) (lf 1515657)) (node (lf 6375989323) (lf 855760899175432204) (lf 6375989323) (lf 6375989323)) (lf 3342663) (lf 8043645201829859950636))))) (node (node (node (node (node (lf 286725) (lf 918828887084433452) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 15704342628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 828759097855049740) (lf 13893198023) (lf 13893198023)) (lf 3178833)) (node (node (lf 352267) (lf 119858847760436) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 1130511268676403222) (lf 12550856883) (lf 12550856883)) (node (lf 123710025195727) (lf 8781505945485701529622) (lf 123710025195727) (lf 123710025195727)) (lf 12482723851)) (node (node (lf 29139004497941) (lf 105565599039546) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592315) (lf 1130525565012131902) (lf 4362592315) (lf 4362592315)) (node (lf 131407344681134) (lf 882809992917844030) (lf 131407344681134) (lf 131407344681134)) (lf 7822194189957278826520)) (node (node (lf 15101075613) (lf 116554944118856) (lf 15101075613) (lf 15101075613)) (node (lf 98531217785703672605851654) (lf 7231916385199915925512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3211529) (lf 774704904660156444))) (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (node (lf 129754184654988) (lf 128649974825060) (lf 129754184654988) (lf 129754184654988)) (node (lf 101553901283135817486237712) (lf 101165136265236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 810731505138958360)) (node (node (lf 6346382602072256233604) (lf 102266795671606) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 137999044706330) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 1071957876719599642) (lf 6913040483) (lf 6913040483)) (lf 1105992)) (node (node (lf 100065759912070) (lf 8265096210403906191418) (lf 100065759912070) (lf 100065759912070)) (node (lf 532542) (lf 1130534362850115672) (lf 532542) (lf 532542)) (node (lf 2056419) (lf 1071965575314260038) (lf 2056419) (lf 2056419)) (lf 100065759117336)) (node (node (lf 12013854883) (lf 128650377510984) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 7453340364479616499720) (lf 48933703852041) (lf 48933703852041)) (lf 3326223) (lf 8043645193033766928412))) (node (node (node (lf 2483134469) (lf 6863008549512073887796) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 137997836746760) (lf 16040468655) (lf 16040468655)) (node (lf 48384216432660) (lf 107764488110100) (lf 48384216432660) (lf 48384216432660)) (lf 981870490002604060)) (node (node (lf 1695883) (lf 981884780365283382) (lf 1695883) (lf 1695883)) (node (lf 12416639157) (lf 1130512369261789222) (lf 12416639157) (lf 12416639157)) (node (lf 61030076801099) (lf 828759099599880230) (lf 61030076801099) (lf 61030076801099)) (lf 15033491552)) (node (node (lf 972878684850667656) (lf 918839882200711232) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5570650179) (lf 74772159561736) (lf 5570650179) (lf 5570650179)) (node (lf 1777849) (lf 972881979022901310) (lf 1777849) (lf 1777849)) (lf 954846689523990552)) (node (node (lf 1368103) (lf 112157031956556) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 675616911396077580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3178789) (lf 85769423978524))) (node (node (node (lf 1122439) (lf 918833285130944564) (lf 1122439) (lf 1122439)) (node (lf 11879702701) (lf 16844668948) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 738672805079711766) (lf 1794139) (lf 1794139)) (lf 918833289358835764)) (node (node (lf 11879456905) (lf 12214632502) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 1130507971886301232) (lf 1531963) (lf 1531963)) (node (lf 15906726061) (lf 12348686378) (lf 15906726061) (lf 15906726061)) (lf 128649974808587)) (node (node (lf 1286173) (lf 12885819456) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 7305649318299359805448) (lf 55530505183301) (lf 55530505183301)) (lf 7382745150) (lf 954846691403137048)) (node (node (lf 1515687) (lf 1008922872280514644) (lf 1515687) (lf 1515687)) (node (lf 129756131049668) (lf 675616912738271244) (lf 129756131049668) (lf 129756131049668)) (lf 3309887) (lf 819749697698054188)))) (node (node (node (node (lf 286731) (lf 112161729380396) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 15704391786) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 882806691430170636) (lf 16040714439) (lf 16040714439)) (lf 3318163)) (node (node (lf 1663115) (lf 128654940913716) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 1130522263792844822) (lf 12550824083) (lf 12550824083)) (node (lf 15034212558) (lf 7969903249436533407766) (lf 15034212558) (lf 15034212558)) (lf 102263641915450)) (node (node (lf 83417800140907063963435012) (lf 8633941019886220738618) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96111964126363120197550110) (lf 1130522266879852612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 62129789599792) (lf 972881985465417790) (lf 62129789599792) (lf 62129789599792)) (lf 6715425574329711493144)) (node (node (lf 123155772539024) (lf 14630469704) (lf 123155772539024) (lf 123155772539024)) (node (lf 113263053914246) (lf 7969786148149640167432) (lf 113263053914246) (lf 113263053914246)) (lf 3326217) (lf 7822230220953321111580))) (node (node (node (lf 1335435) (lf 11543642156) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 1130480481410842632) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 82468740972564) (lf 6107603027) (lf 6107603027)) (lf 10201686040)) (node (node (lf 7527046286980775231620) (lf 8633913996089433210934) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 137999715483684) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442819) (lf 999889283538305060) (lf 15772442819) (lf 15772442819)) (lf 981896874993221643)) (node (node (lf 48929945346069) (lf 12483067962) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575601) (lf 6124949611188743929864) (lf 12953575601) (lf 12953575601)) (node (lf 1859763) (lf 122058139484240) (lf 1859763) (lf 1859763)) (lf 819738702581776408)) (node (node (lf 55528894275619) (lf 954875278034370636) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 7305793433487435923464) (lf 58829979607107) (lf 58829979607107)) (lf 3277077) (lf 954848889755303964))) (node (node (node (lf 9463472261) (lf 8043600170231632674868) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176731410598) (lf 1130488178260787212) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295908548) (lf 118759604551700) (lf 14295908548) (lf 14295908548)) (lf 94567060275244)) (node (node (lf 927837190414745734) (lf 112162400469046) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12416639129) (lf 1130534359494672422) (lf 12416639129) (lf 12416639129)) (node (lf 60480320978986) (lf 909828290939273254) (lf 60480320978986) (lf 60480320978986)) (lf 835595)) (node (node (lf 85231410240267290920763402) (lf 7822338327135587500096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 828744803935240200) (lf 14161584323) (lf 14161584323)) (node (lf 2056379) (lf 891820483728162884) (lf 2056379) (lf 2056379)) (lf 83569729404952)) (node (node (lf 88859811120685952352403462) (lf 119860995244116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 76968632680460) (lf 1679437) (lf 1679437)) (lf 3227943) (lf 7822230229749414133804))) (node (node (node (lf 1122313) (lf 1053941275965325364) (lf 1122313) (lf 1122313)) (node (lf 12953460881) (lf 138001997414420) (lf 12953460881) (lf 12953460881)) (node (lf 51683154083914) (lf 792716001010860054) (lf 51683154083914) (lf 51683154083914)) (lf 98962757812235)) (node (node (lf 1812111379) (lf 981884781036519478) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 1130525564072607792) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129856929895) (lf 1071961172301299754) (lf 62129856929895) (lf 62129856929895)) (lf 128650377510923)) (node (node (lf 10537361549) (lf 1008911876358930496) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 6494001586253917896712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3162371) (lf 10201382936)) (node (node (lf 1450149) (lf 116555749572692) (lf 1450149) (lf 1450149)) (node (lf 129756131000460) (lf 693631311247785996) (lf 129756131000460) (lf 129756131000460)) (lf 3260741) (lf 7822257251347178405932)))) (node (node (node (node (lf 548899) (lf 116559775957036) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1053962166686482522) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 972878683977744396) (lf 53331750412361) (lf 53331750412361)) (lf 3252619)) (node (node (lf 81000833945388945089052676) (lf 981883682330198068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557179412) (lf 1130494776270176282) (lf 3557179412) (lf 3557179412)) (node (lf 6510329944) (lf 84667764391962) (lf 6510329944) (lf 6510329944)) (lf 1053944576715079738)) (node (node (lf 10256524826167014998022) (lf 981886979388538938) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911309487) (lf 138001997496390) (lf 105015911309487) (lf 105015911309487)) (node (lf 811091) (lf 107764488208452) (lf 811091) (lf 811091)) (lf 98966247473176)) (node (node (lf 1335331) (lf 15704342600) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 891813890416492552) (lf 48933166964805) (lf 48933166964805)) (lf 3260685) (lf 810733702350274588))) (node (node (node (lf 1597603) (lf 981879284283686956) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 1130493675550572552) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 101166210138132) (lf 14698569923) (lf 14698569923)) (lf 810733704162213916)) (node (node (lf 385035) (lf 105565330604086) (lf 385035) (lf 385035)) (node (lf 105015642742935) (lf 1130512369127571492) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778798116) (lf 891813892295540772) (lf 6778798116) (lf 6778798116)) (lf 112157702848523)) (node (node (lf 12416393367) (lf 8634058113476532584506) (lf 12416393367) (lf 12416393367)) (node (lf 17248559281) (lf 7305541231908302716936) (lf 17248559281) (lf 17248559281)) (node (lf 974951) (lf 1071978769453793374) (lf 974951) (lf 974951)) (lf 837753100420202520)) (node (node (lf 10773132750418740527108) (lf 123158993305676) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 891787498379329544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3277079) (lf 10469802012))) (node (node (node (lf 13221601413) (lf 7084387492795500675124) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605713) (lf 1130500272888872972) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332377) (lf 972881979022753812) (lf 53332287332377) (lf 53332287332377)) (lf 1008900880973791243)) (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 106115288703129) (lf 138001863180330) (lf 106115288703129) (lf 106115288703129)) (node (lf 131407546245323) (lf 1071957877524906022) (lf 131407546245323) (lf 131407546245323)) (lf 917515)) (node (node (lf 102814874558611) (lf 116561118134336) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 675614716265152520) (lf 15235342531) (lf 15235342531)) (node (lf 17181917420) (lf 999907975236288582) (lf 17181917420) (lf 17181917420)) (lf 918817893578801176)) (node (node (lf 11879637157) (lf 128657088397396) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 882782497342128140) (lf 44535388872717) (lf 44535388872717)) (lf 3162411) (lf 6863008545114027376684))) (node (node (node (lf 9740205138888510980100) (lf 918833286875807796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 138004682096660) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 891813891356016662) (lf 122610245066907) (lf 122610245066907)) (lf 12214951990)) (node (node (lf 5570256915) (lf 1008906378800791606) (lf 5570256915) (lf 5570256915)) (node (lf 32438948806682) (lf 138002266783818) (lf 32438948806682) (lf 32438948806682)) (node (lf 7449960551) (lf 972878686393663536) (lf 7449960551) (lf 7449960551)) (lf 702645109585575960)) (node (node (lf 6375596059) (lf 1053947873438023744) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 7453232278088559411208) (lf 954875284410613892) (lf 954875284410613892)) (lf 3227907) (lf 981868288496320536)) (node (node (lf 12416589961) (lf 14630568026) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 828753600296828940) (lf 6376005711) (lf 6376005711)) (lf 3227975) (lf 837764096207568940)))) (node (node (node (node (lf 1204357) (lf 954857685848326188) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1053962167089184858) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 891789697402585100) (lf 62128917192781) (lf 62128917192781)) (lf 100064618266635)) (node (node (lf 95118293049477) (lf 98963563528244) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148162724) (lf 1130507970409906202) (lf 12148162724) (lf 12148162724)) (node (lf 17248821471) (lf 909828290133966874) (lf 17248821471) (lf 17248821471)) (lf 12885426187)) (node (node (lf 100615582834835) (lf 918836585276473402) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565935550638) (lf 1130525565817438282) (lf 105565935550638) (lf 105565935550638)) (node (lf 2056439) (lf 909835988728627270) (lf 2056439) (lf 2056439)) (lf 6863008534118911098904)) (node (node (lf 3422904355) (lf 128649974808648) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 999900281473581064) (lf 48933166964745) (lf 48933166964745)) (lf 3211535) (lf 819740900799725596))) (node (node (node (lf 1409359877) (lf 94565517000748) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 138001058430984) (lf 7449468967) (lf 7449468967)) (node (lf 48384216547396) (lf 101166881308692) (lf 48384216547396) (lf 48384216547396)) (lf 954848888546885643)) (node (node (lf 1187975) (lf 8633941017687197483062) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 137999849701414) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 1071957877390688292) (lf 61029808136231) (lf 61029808136231)) (lf 1008922871206674443)) (node (node (lf 119309428007063) (lf 102262098395194) (lf 119309428007063) (lf 119309428007063)) (node (lf 5033730115) (lf 792708304429285384) (lf 5033730115) (lf 5033730115)) (node (lf 2023641) (lf 8781532989073698357310) (lf 2023641) (lf 2023641)) (lf 864774698050256920)) (node (node (lf 12148121765) (lf 13691125836) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 972852292208951304) (lf 129207314784459) (lf 129207314784459)) (lf 3244315) (lf 8265123215508996046876))) (node (node (node (lf 73735) (lf 105565196386356) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 1130514566540247052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493337) (lf 972886377069330452) (lf 123709622493337) (lf 123709622493337)) (lf 94565516541963)) (node (node (lf 9731940489) (lf 8634031089679745056822) (lf 9731940489) (lf 9731940489)) (node (lf 12416622745) (lf 138003205521450) (lf 12416622745) (lf 12416622745)) (node (lf 1126030764565946570) (lf 7969885243834116915238) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 123152013983755)) (node (node (lf 837755303000948874) (lf 123158187999296) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1613893) (lf 7305604282303086018568) (lf 1613893) (lf 1613893)) (lf 7449862207) (lf 8043735262827291246616)) (node (node (lf 12416589991) (lf 981901274516242516) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871749) (lf 972854491231715340) (lf 130305886871749) (lf 130305886871749)) (lf 3178801) (lf 8043600165833586163756))) (node (node (node (lf 684626317392527492) (lf 954862083760619572) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282405043) (lf 137998775959574) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331803290) (lf 999900282413105174) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 100064618741814)) (node (node (lf 12013756563) (lf 1053942375477182518) (lf 12013756563) (lf 12013756563)) (node (lf 137451504287898) (lf 1130511271360757822) (lf 137451504287898) (lf 137451504287898)) (node (lf 16040935630) (lf 7969876242132420296752) (lf 16040935630) (lf 16040935630)) (lf 702645111598841880)) (node (node (lf 12953297049) (lf 112157031759944) (lf 12953297049) (lf 12953297049)) (node (lf 1630279) (lf 101164196904968) (lf 1630279) (lf 1630279)) (lf 3293443) (lf 83570400722968)) (node (node (lf 828759099600830600) (lf 15033221216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731147) (lf 891789696731267084) (lf 7449731147) (lf 7449731147)) (lf 3162443) (lf 864785693166534700))))))
set_option maxRecDepth 524288 in
private def p27071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c54b8acd07f214240bb8a2d128602ec10285a50bca098a71bc06300ca2b1a705c087046a153c2a6854b1c160fe42848a2d143a250c10282630bbe15c42ce85cb01762114717c14d152d382e2a68acb162e211420185d30b0217ec1c383431be22c726e5cdcb15f521160ce81ca8afb211470580d10afa01a47178e31809e38ea717ca3d01b62bb22bece0b0166211405a8659158208fc0318a8115a206747188a3d1c0238bc54d81c901e617442be85b7022a04b45344e3183fa2b92712c2051285382e4228659158202d471c8ad11c7a03240668e251c1638da712c19d1c4a08fc031854d0a96372454d8e3f039612fc57484071c622bac05d84c90b3e15d43008df315de11ac1db8e4186760e3a71fcdc91536389411f80630b9e15e42d080bb02ee37cc5774e3d8cb22b0405a884515a206740458e391c4a08fc031854f0a9a152c295851f063a0c8416482a31b76038415f81c9019e37242e78a9b0af2168405d817715de10342048ae915d612fc2648941029a286a71dc13500fd38e60438ad09c6f389411f8063017616842bc85cf1c5e38d60318dcf15a138be2a782a31c5d382e7008e0a9c67061c2464e318a9a372454d817709222bba422c8450a9e38be18d832d15c938b6029807e908b196405a884515d938962a6854b07fe100c702caeb080e2ba2422cac115a2067411f8063054607242e785790b42295c04180d707f202ec4228dc9153605dc7028aee9b9302346e44e0581060fe42e685750c0237cc204840d15d62ba426483d306860eca6f9c54d092121165408e0b02f6378c6f98aee8cb302d42a782491c0a37d46ff8659063a0c8416482b715ca0c8c11d808714b2084c4218509151a05cc0ee8aa71576378c0b38e249087152c42184f71089196605a8dff1c0a37d4124806b0a9e02e418e8321056e2b9452c83230a9a084c00583f107f2101432c80cf0316123459146598a96197427b86588017021c10980d5001538ae2038b189c5303ac0798db11531389e03980050229389606a80471c47025412f8e218b26387e30d85e09c2f385c05d4e1d8c2e16d270dc5b51c33185c2d04e178b4638566c481149c0b077470245e58b021792709c17302ee2a42708c009070d002e11a854d0a96097c6e385df00160184032857114fe2a242eb8407041213245454e0f810a021c54c4e0d81ba03645234e058492022c03580b50a9e0c741908323055a0adc07080cf1c0238145698a8315ca2a7411d8173010a0fc40308dc701ba2be2703ce071c120844705ca9b02e62a02704ca9902e629fa703ca7b02e62a52702cae51566084456945b18c3216c2701c073017637066e085849bff079c56945c18c2a17026ecc54f06560ab418d40b5816a379c57840b59bb202d42a98251044937f611880630a9e02ec6e385a1064615e418d85cf054607226fcc173022937666ff82a31bf202d410f8af11bfa293406c805f15c608bc2a78dd9063a09245678a771b9e00fc2e585710b0a01cc57e812d055e2a4a700c16f1bc537fe2a78dd9063537f60f88afc9bf718642e54df9816a379c6fa4df78c3616f26fac553044d37ce2a7854d0922122c0668187063937c620484908be718642f94def87ea01940bb8ded817616842bc85f7070937ae2de8de98c36167a6f3c54f1bcb0914197831c816b02d457e4de38a9e15346f0c08d02c536ee295851f00d201ac15f8dba816b02d405c4ddd8ae2161403940b98a9e0cb418e40b58a9e02e406080c515c602d41228af104222af41098a6500aa029c1248acf05460abc549816f1bb9377e2db86150ba1377655580f302e6018c53b81f1149a04b401f80d91bb704540398db58b6218642c24dab8c3616aa05ac54f1bb20c6c6d58dd9016a2b8c6da8a929bb30cb457e4dd7819a12426dacdd701d603cc6da4d83811e360a6ebc0610a9e0c6c18e82a3045a092408e8acf0b7206740e48dd58b02174a6e9c4a9099937462e980bb0b0216926e4c54f0a9a372205ac0b5155605cc5498afd1b97153c15780b9865a0c6a05ac0b50166153c2a6808d02c6059c0b78a7714ca011404a85930aea178405c80b30a9e372c18e8323065e097c5784dcf833a07226e5c54d018a03346e58dcd89222ca26e5c54f0a9a05ec0bb8a931556372607c81649b8f097c6e2c0bb1b87177c6e0c6190b3936fe2a6854b08020ff46decb1b080e2c826ddc54f01920c826dcc54f1b6f03041904db59b622aaa6d9c5370ac536c62a7854d1b5f02340b24dad881a12426d5c2af15f936a6126831c8353069c0d485329b4f09441924da584fe0a726d1c31d1b4303342474d9f8a7a15ac16685489b3b14dc2b24d9b85020b7e16f829c9b3314e42b242fd8a9e0bf26cbc5331b2b00cc01a84b29b2713941df83e6880f023c20383530799364616a829a9b1f172c6c6c6190bbd0bfe2a782fe9b17030c0c7438d80da0e32000c009000a00041fa839b070a045c2fc8d898c2a16da6c3c0c7019600e20d2c1a3034a14ca6c2c06d080e0e326c1c409079936060728135031935fe20880ce88530fcc2144d7d81ca04d40c74d7b81ca35e60338d77828601fa6bac0bf032535ce07482709ae3091c2824d6f948a11ac5254d6d8ada155a6b5c06d06960e3a6b4c3ab08dd359e2948d6589d2155a6b1c10102c1358621984350071357e13d830505e1) (q (ReplayFast.packedGroup 6 0x173c2bc85a10c2602ec12e84fc9c9b153c18e47cb8f960cb456947cb80160cb457b865904b60cb436c80cd018a02d42be854d0a960f3401a8db11586152c2a68407046a152c57a84bf145a1f2c6fa400b80160cb4005854f1c99386603182350a9e02ec2ce85a10ae215e42ef85cf108a38646e74e3383e60892712c5d91c3e098a005c25b1506196412d86d9019a153c28f852b057e0c6c005817302f6153454e8e3315f5002e32c825b0a9e147c29582bf06360c8c05a83ff0afa2b4c0058a591c022a7405a8ad3099239741ff80890afa08d457c80dd0a123892731c21114a1397632c8e5d1585398601f80729cbf15340b9817b152e2b34719ce331bc539762a7832d1c9b0b4418d46d98a9e14ac28f80b9057e0c82130cac9097e2c5212dc25b1b9202d432c8e0f0db239347288261159213dc3764e5b8c36164a6e2cdc504c51bb632c857d1c5e02d427986ec9c5f037456546ed816a19642a5854d080e2b1c2018e370afa08d437682630bbe15c47178a1e8ddb084455681f31585098605a86591b92096c7268e510db2383c2be854d0a96098420386ed1cb3084455c81f315ed098605a84bf033a018c2be82350a9e396472d82090bae17642b885750bbe17346e782a306360c8c1308509162d396e27b80b49cb302d425f857d046a084455b81f5162e38341fc850909ee38960ce80630a9e15342a58a1f128a38940a685710176177c2d082650af20c8c2e7831b1caf0a8c6e74e518a9a152c54b8aa5097e101c5514e4d8db2096c05a854b099238e62798a0e9c6312f42b24e2f8b3a175c104820b0336053455680bb03ea036451c4e258b3a175c05d814d041937f658b87c916451b666e48e0f04b602d42be82350cb2153c2a6854b157e2a6403184bf15b2101c3e48dfd15b62b841ff817708d602ec2ce859f0b4215c42ba85790bbe18042e786d903923866151831b064613cc13246d98a96153425f8ad9080e2b6c1ff801709ee0eda27cc055014d096e6e480b50afa08d432c854d0a9613e420387c904b62afc5708a9915b610140448dfd00c61f24570854f02ee1b6405d8dc70b420c8c2bc831b0b9e0a8c0e64dfd80d2034406c80d5147638c452a46d98f922b8423581770112018c6e4820f0db202ec06880d901aa28ec52a8e2d1ca91b66107808900c6153c2cf85a10aea15e42de86010b9e07340e582a30026005c6dc832102a20ec40628167079e024c0568a5484b713e43e48dc9016a15f411a865904b61bb42648df5152e1b645664df5810e018c0ce884504121734421c61b0bb11b6605a86590afa13e412d86ed09920ffc04382350aa615342a5817708d61b6441a822503e607d442180bb0b4215e456185cf1089210e06c8a3e8ddb021c3e4854b0a9a101c6e48069154a2b2458f8177033a10146fe80d101b203545228e3114bd096e04387c90a9615342038dc9046a1bb4284825b10862a945648b1f02ee018c42284051ba1293e70c85ce908715342a584c91646210c0318a4f0db1210e1ff8b23010e210c2bc85cf108a2b2a421c5a1017605dc55346ed8f92372411a884307fe132427e86130af2173c3768acd15af018c42246ed8a9a152c3768a1f108a293e2358a969087021c3e4854b0a9a101c6e48235154a2b2458f8063108a10140bb85cf0af2168405d80dd16391f262068df289f3372405a857d0cb22b5c27c87c90f9708d42a6854b0a1238ec12d82051436021c71b8acb162e2a9c42284031ca2173a3e4c54f0a96389451644f995ae196471b8dc9016a15f411a84f9152e21142e585710bbe2a9c06e85091c7913e62a98ad7108608940d68a4f010e196471b80b50afa08d43e48df509f21424565819d108a17342ba85d909e2082227cc08b1b9208d42a7854d0a961f2c5168a1d1286027471680a509f238341e480cd1c5d37d6043854f0a9a2c747298ac901ba14240ce8dfd143a05344a147c98a9e15342a584c91346250450d8a27029612ec3e48367014a2732421c8430169293e2be80b51bea293c1fc8403162d37d603480d101b20354517813500fe007c0914a4f9bea2b5c04386591c6e372405a857d046a153c2a68a4f0182030c18e8e570316084c2468e4c949f37d456b86591b9215f405a8e391086084c52e8a4f14c214241ce87cb1c5a28ba421c54b108213c44214e4d810e294c5278a631c9a211272bc2350a9e15342a588330fe621042788e2e9c9f167430c859095af2b5c51d8ad91c9e0e7456e4e558116013c0534e3b8a9e152c27889408f97153c2a68a1d1286052c3e54e2d80d238ec56fc04f02e12b5e05a8ad90806372470786591c6e01a42be82350a9e153456e80dd0a1228744a189a51c5e0e6c1ca80c115be2b5c09e8e2c9ca70ffc2018b149ca315e40a68e488b0717f405d85830b4d38462e585d30ae216042c285fb1c21393e32c8e371b9202d4723857c9c9b173c0bb8e4b8af239262d080ba9c8f383411a854f0a9a383c54c8ad915ba28ec2018509143a250c0a68e45817616742d085710af216142fb8e119c2201da721c6170bed38be6e4854f063a0c8419182a304ca177c2b8859d0b9602ec0e68e2e9c7f01a415781269c73021c71b82351c1638e442285cb0b9e15c42bc85df0b4238f42848b17154e2c8c2018177017538f62a7854b145a250c10282629c73021c11a854f0a96) (ReplayFast.packedGroup 6 0x14ac28f827d05760b3c3f280d101b206347168a348fcb09f41518233060e1f92349c0630d251f96031825f0bc6185c2e786939b9e2a62348ca97153e14ac28f854b0a9e29e416182a704fa22ba2d5c257155d16260ec822484df0cac54e425784a6379c12b852b0a3e09bc54f858904d609f40fc8e288b1309bc54f82570a56147c2a58307061a200c3f282c91c510bce18687e484fb0c342a58307117d09be0fc8dc904ae14ac28f854b057a09bc135827d0fc909be295851f057a095c2a5826f117e09f61868af284df095c1838af284af14ac28f854b0a9e1fd4135890f1bce38546e481f9057a3862129c2571bce094a12bc25304fa095c70a4269861622ba12bc52b0a3e152c2a78dc903f20af445782571b76243a12bc54b0a9e1a4c34b854d126e154c134826f128a058c70080cf030e24f42428afb08120fac57c841f1241094e13e852b0a3e152c2a78d91152a372471e825315ce0bcc12b890e85e72b446e48a8115ce38f42a5854f059222bc55882a703b22b02129ce3d0a96153c12982e1121d094e71e8dc90a56147c2a5854f04a6095e18582f3115d094e12b82531b92153c2a586950d222a1456a85ab04222b1455a819d03e208345208a6d0bb638bc09686170b1201ca71ecdc90a56147c2a8854b0a9e0ce415e890f1c3322bc6ddc30b15e52a5654e8a9b153208440f98a949b2338246c880b9153936467048dbb01722b922d5c1d903be2ad41088ae684fb14ac28f854b04fa0c0c2d582f704f609dc54c8dc9060e364471e81d91c320b0c45f4e3d9b9214ac28f854b057a0a744294d918a56147c2a58e3d1c32364415e88529c7b14ac2a58863117e0b1c14d4e2983c60aea2d5c5ab1c5207cc54e4e29952a084454d8e1583f22a722d5c30d0b552ac61998e010af2295c10a8ab08b57372417483030a56147c2a583070b5606b470a81d9058622fc14a8e189c2b3724295851f0aa2152c15e88bf11f307bc19c45ab9b9202342a6852b0a3e152c2a785290b560af447988bf02c6061c47c848508e2125c2178453089a237a2d5c52b0a9616ac1638d91117d16ae6e4854b0b56214c14a8211042a07e47008a568b5714ac28f82f383ce0b0a13ec2f305ea09f413d82770b5638a470a8a35153a07dc0f88a9b04222a52714c20f153e29047148a5b01be05bc72a4e29842a084c55a81ed15cd16ae7148a9f1b922a147008a5b14da034c0968e2f00be01cc2c3861b0b5602342a6854f14da043c0b381629c5f00fc5364e298a9e382470a831d0a962a7470cc2c905aa214a70ace091b7602e46f38ae49c130934703c245001536ee6e4852b0a3e153c128800b049a02e419082bf1c0207742bc4db98b56186c2c34d77953213245524d6f9ade28d2586c54b0a0d2aee208848c956f0944557c00b049a2a1a556c06115c238a40bd811c855f153c1578320951f037c72a4a878a96140253ec277052913ee70a80630b46174405d84fb039d29ee1048a51817637a42ec49a58c32175a2bcc5791cc629524bac54d0a962b6c2038ad88f970c8c13246ed8c2e173a375ca7f14ce28ec2c0c12d022915f606c80d5145d15e610b8213155d15d630b85888ae3018c730425d89922b2212dc0610af1002e32c80b50a9e15342a5857d046a096c005825d159229f4717808f080e018456384030ae22afc043857506360a8c05c80cd079a00d46d88a9702e603cc2bcc0bb0b4215e42da811c8aeb097432c800b159202d42be825b065a15c62a5854d080e2b1c2018a7d00c238bc11a854f0a56147c15f831b0db20c8c0668e5f157e021c05d859d159615c428485df04c9097612d80b50afa08d432c854d0a9614ac28f806304ba36ec15f8db90db203140668575080e0f34011803506760d346d886eb15122a1c53f8403097e21142e985810bf60e1c1cc8397146635dc54746eb9c1e152c2a6840700c608d45698af5153a067420184bf02e6072c2e785790b422be4309c0dd017515d612e800b15ed09760f9825d001602d42be854d0a9607f42ba8407157229140cc861301b2018c11a8b1d0a12098c2ef85710b9613dc0e5461384222b6a2bac1fd016a15f42ba8ab7146e12fc55d8509073a26922bac0b50afa002c03182350cb206642ba8a4504c2394c58a80d9039638441ce8b1c8aeb02d42be825b0aea097427b857d1c1a066403180b5046a072c2e585710b0a184c521804100e604b45374613816a100c2e585710bbe184c05a857d046a291c2848e3d1475184e047854d0a9638441ce8399161a02e41a680cd079915d6031823514f628cc544819901b2100c25f81cb1c220e74546425d8016096c05a857d046a19642a7854d0a9614ac28f87cb06360afc12e857514fa2a2c20381f3151229ec25f82111be915d632c857d04b6002c3e5825d010e147c295854f06360afc15180b50aa615342a580610c26023c2ba81f30172089455680cd04220f3442080350dda36c454b45758cb2147c2a5854d016a15f4005854f0f960c6c151852b04b60afc12e80610c26101c0438235033a373c2e685750bb20824108821303fa07cc5288ab7146e380420180d91c0e3862309c087046a2b240ce8dcf0b9a15d42ec8209042207cc55c425d94fe2b6c030854f06360a8c05a82350a9a152c04784071c9a03341e68abf15b200d420184bf1b6225d437581cd1c12))) (q (q (ReplayFast.packedGroup 6 0x29fc1578ad29d03017c58d8e81162512f625e851c9d77036c56e4eb7804a399a588c03d01310a9625f8e44815b11ac1528eb708d6009405642a5804a11ac5908adb0476293c0bb808500be0a9405d80d915d6379c58842a5804a11ac5908adb0476153c2d086170b9e02b4581832105460a945648eb99bce196275bce0916052c462af8b02854b017c6e740ad8abe2c82012c54d0a9602b4012808f080e102c1e68b19069a2c4402183991646021402f80db07ea2c34116824d160e05d47474025815a2c7c2368025010a017c59180db07e62a1c116824b049a2b345838ae1033a05d405d859f0b42186c30b85d90b9e08346e784cb05493ace1f9805f06863aca75ac05f1d670e741c34ead86562bea755c0d901a6295a056c0ad019a3a9e2a584fe8173181c21340ad961a02b405c846b02ee02142a783f108162c0c7568b1d06423a6c06d82a301e6096c1178de715d502e6235854b0a06102c56d40ad9d5602e411c8ea708d605dc012808500be152c74d8b1d01e6036c1fb80bb0b3a167c30c861b0b0a181c2de85d9029e141c58e80db018e030c2078b15073a37bc0568206817311ac2a6854b15b602e4047840b00560f32753c069004a02e411c8eab0a963a9c2834eb180be0e741c44ea7810a11ac58e80db02ee017c1fb80bb0b3e186c2ec85bd0b3a1864303858500d2031c061840f162a0e746f78207015a053c07580051cff01d4738c12b024537be02f8e70815b059c2a9820f1bde029c056805707cd37be58e83f714be024c2428424817311ac7538974804b009405c824d1d622c1a05cceb1160e02e457d4025804a02142a6854b1cfe023c20583cd06763acc116824d160a37bc74a4eb39cfe3aae2058b0c9cff00942358b03049a02e457b402588d615342a582ed1d56009401580cb1cfd3ac61768ae09d5b2c0c1268eac9d5f03840674ead855e2bda755c2ed1d260bb4753c46b0a9a154c2a58adb011e102c1e483cd06760d341f78ea71d532b740428def81b60e746f74ea7845a08cc06780e315a13a967338ae09d472c84750c55f163d3a7e5498b0901e60bb40aa4e338abe38ca2d3c5a701753a761768559899211b42ac820c9d372a442358a8a9d333a6411c823b161a2c2274ccad5161a389a74bc6170aed3a467138e909b7b15342a58dbc9d2b15342a58b01160e101c2358b029d2725d42358ae09d232b5411d8b089d070f34741834d15fd19767078e9102aa03cc32e4e919bd60bb473b4e8f8176167430c858500ed3a361e783c89d1704b408b4e8980be00ec03b45598ab61562743c1631aee2aaa742c4c9076d389e11c8e269d07167430c858500be3a06021839900ed39fe1e68ada9cfb39742154e7b9bb22bea73cc5750c150ebe11c82ed002a005c0aa83af0419391602f8e449cef157c5704e75880e2c7a2acc1a1033e1472177c55905de1472729ce5316360fec5904e738b3a02ea738c00700ed39be71e823315a9370e0ce8dd084cb370c1324e6d8a9a152c1fe84011606101c5804e699cd208fc1208ac49cd32b3c11e8b089c5738ac58f4845897e21126edc4bf1bb50aa617785591cd10a9615482a50a3939ae26489369ba337440e54e69868e0d2428e4e678abe2b8a732c1f915f5398e0ce82ed041e081a730c30b114d38b61858e2c921315342a788b9061a2422727c05f1c9d397e2ba85e280f7017c03d4e5d8926122a727c04100e5393602f8e029c7b08e41178ae69bbb017c6ee4e3389922c7a713c24115c5376e1cc83869b7f017c6df860f0ba6072400980071bb536fe02f858d0b72389a527c4051b7d073652781cc9c5b15342a78307115137766ee859c9c53153c12283209c3338742df4de9803202ec6f485728bbb183c2ee4deb9bd62aaa70ac069024537ae1768ae28bdb185c2f645fd8bd217f26e0c2470a0536ee72780ba9b23167c05d4d8d85da02ec6f5814e956b2b441768ae6955f017c0698aae956304b45354aaf812a01d454ac5750b292a162a7890f848a0c72401c087040d1a4e2ee860f0b3113e604580e3043e13e2348cde7153515fe307857e8cbb2a442af8a928baf0e742e5c0bb1b8201d22d5c5a50175162654f8dc915090bce54182579b922a72129c277052d058e12982570b56058c2e5427d95e607f452041638cba09f4573854d0a9e058c700816714b629b404180d5008a02542c886190bae296c0418ae715aa08bc104819d03362b1455a81d915e509f66e485510aa609f42c482f30d220ce470081f304551626295851f0aa60b0c15e81d905920894349427d8a56147c2a983230d2609a41618589057909a6191854b0a9e09f413447f58bae363412f46918a96153c34847e58a12251217bc27705ed1a4e2a5854f0fea0c1c40145cb8b56095c12986930b962a5a349ca9f0aa2152c2a787e50d261fd4183880305920ce2349c5530d251f9654f855305e61a4e11281d915391a4613e890e85e7152c2a782f30fe9172e12b85ab0aa2071c34883230b960ce232ec5530a96022c113865c8b97095c54d85ab153e08cc12987e50d26172c30c85df04be0374553493d955624862af8aa88fcb1f942d5830d153d1f9612b82530aa6152c2a78e330fe91a4654b8257153616ac54f823304a6152c2a786910d2a243c18586930b9e185c2ed820b15311a462d58691152e095c54d8a9f04a6) (ReplayFast.packedGroup 6 0x13242848945029a02ec2d086170bee38c47594e0b804a1044584819f155a37f411d839d081210341f880850292017c2a5854f1c16132425e80bb029a250c27989449c17017c57582611c1512f62d086170bee167430c8607073a153475984bf1582122c28484bc9613078c0cf80251bfa1024066854f1c762c24581831d06562bda584c0250822067c55680cd0a96153c2648941097e2c2271dc19f004a10445568dfd047610241f880cd010a017c2a7814d0176168430b85f70b9e3afc0ce84bf1d66073c75e8b029bfb0094208819f1bfa38ec32c8ad49c7700942088dfd073a067c556840d0292381a4a1c54f1c76250a723c235047e2b02703c05f00de2b4455f84bf1c8d37f60cf8de715a924662048ada833f00940cf80db12322c3a6f7c2a7099222ba587c4831bf929862068b16923300940cf80d301b6298404580d915da2b7417680d10a9a152c2a78e07091a392c0d08def164a0f2456583e1093a12fc58789189c9701ac12180ce9c0f00942048e069bdf068458e8b25099237ba703c19f01b603640128e45163a2bb456e82ed0992078c6f7c54b0a9e131c5654b0f873e0e64587419f8a9a00946f8819e9bb70e8c2124dc1811e15342a583cd069a00ac1e4855304863aa4067419f804a15340cf83f1092106862a58dc0833f376c11c8175004a021402f854d0176167c30d85d9033e37bc0d08e649bdf067c012854d068a12426b4c54b1cb11a5e1218b0c855f05d404282ae868b10342088b1a833f376c11c808502ea017c05d859f0c36176434b81a1033e168430b85f70b3a1864303858505da00942418b1d073a37bc10681e315d6392c2848387084e0d146b44dc380be15660048076897b124c21541a185da08e40428558833f1a5c1bf8ddb047202140ba805f0176167c30d85d9033e2b241308dc2833f0bb411c80850a96153c23684c9041a25040d0819f09791a5e012854b1c0e1a5c59084111cb3092c2834e079c0e376c11c808502ea017c05d859f0c3617641768e7b15922bac0ce8e59040d381e012854b1d02090c34b8b210822140a34bcddb047202140ba805f0176167c30d85d90b3a1864303858505da00942a6854b0a9e39741ce8e07079e0eac1e98e890d2e082c248820f018610440558a649d0300942a58e7b164210446e04e7b9bb608e4042817500be02ec2cf861b0bb2167430c860705da009472e854d1c0e0eac1068491033a10445674e5d8a9a1244722c4111649381e2a6839d1cba10926edc0251bb615346f84ddb804a21146ed8e07048205d4012808500be153405d859d0c32181c73d8e451cfb15340f18add15a214241ce8e7c9cf7381c70980249ccb36b458a4e13848202140ba805f0176168430b85f70a9a2b6c55f8e131c8b36b456c4e13897e3acc56e4e07804a21145714ddb8f92394a6ecc2a71b7d372e119823d158121162a6841109210abe07980ad854e096a012c54d0a96009405682af080e2c647038dd90d1e2c1c4228dcb1c25211659488450476100c042805f033a12fc6e8468f9bb202140ba82ed165208ec6ed854b0a9a101c58c84030d1e2bbc7228b231c97152c2a7850909ee2512347c54b0a9a101c6ed8b291632100c11d805f0176167430c85850b42185c2fb85cf03c62ca411d8b190806017c2a78acd033a12fc0e7868f070e0a8c1538009152201d409581269c0f02b45704ddb8a9615342038b19073a2c8a157c0ad055e376606c8e6515dd131e25f8940855f02b458f82af098e2c1a422cacd1cf61962263c025015a002c2a782451d5a0c72157c025015a2ca41ff808500be05d412080bb0b3e186c2ec8e9d15c1093e263851c815b00941278845015a036c75c8b04815b0abc01280ad049e2114556823b149e05dc042805f017616742d086190c2e181c2fb8dd90cb23a547258b049bb30094527808502ee0abc056824f108a2ab411d805f0176168430b85f70b3a186430382431d86376257fc08f00be15342a5839d1d6213bc57f4dd9960a376457c4aff884e0f3c1c2833b079521162af81e715f9093e0128845049e2bfc06c80db160a09145764aff804a02b4422824f011e15342a580cd079a0d3419d822d149e05dc042805f0176168430b85f71c0e0094556805f1d2a2b146ed8afe849f0c0c127855f1d25211674088451d77036406d8b051bce2bb2422c2af004a3a042a5854d015a101c75d8ec5149e02140bb8aad0476017c05d85a10c2e173c422800b15893b160058b009d770094527808502ee0abc7408aad0476017c05d85a10c2e173c2fb859d0c32181c2a5854d015a101c75d8ec38a961534203854f1c963b06580831d06562bd275dcebb162d3afe2a78b09958a2c2418e4ebd85460c8275dc23b00be153c5658b05033a12fc19082a3039d3a0601280ad055e05dc04282ed0abe3a0275bc34d1d53038c1f74e819d02036c5924e81959e067411c854b0a9a101c0478a4f00be02ec2ce859f0c32186c2c285d9040e3a4c5788e8104260d3453283e10795392e02f839d1c953a4e0fc8afc9c97023c2a6854b090a0e14212833b079e0f2a157c0251d6e0abc75c8ad496130cac5614aad816a2c22157ceb7004a293c0bb808500be2b8c55f8ad5047e2ab475d8e4b055d2ab60128ae3157e08fc74980ad011e15342a580cd079a0cec75442af8b6a153c19082a3155a)) (q (ReplayFast.packedGroup 6 0x398e012854d16331244346c54d0a96153c58c8ae11652101c1768e6b163d0aa6042805f033e054c12186971d3202ec2cf861b0c0200942a6854b0a9e398c3468ad5155a2c0420382a916051a5e0cf8153004a021402f8e7b0d2e3a4405d859f0c36180473e8ad5155a39046e08b029cfb167c30d86010a9a1244347c025010a2ca4570868f1c822c7a34bc69702a539ee0cf8025010a017c2a6854b1cc63a4405d859f0c3618043468ad5155a3904581808f1d051a360cf8153048601ac01281490a9a153c07480cf0d1a157c6f54e6382a6090c586819f9bce067a720c3431d092c4e2a6854f1255067e720819f02ea384c2068b00833f39040cf8e91004a021402f854d0a96153c05d859f0c3618045898ad516022ab4203840d16062c1c154c4c91d3a0aa449b4b13833e3a44042805f01763904012854d0a96153c589855f1cc60bb473ac93709ee24d2731cae1081a2b62720c1531c8205d47314e41833e3a44012808500be02ec720859f0c36180473a8b07155a102458183431d3939d60a9819f1d22021402f80bb0b3e186c2de859d0c321614720839d004a39941768e7182aa001403b4e6595c2167430c86071cfa2b8a720c19f02a63904731c1df15e539061ce80250a9a153c74a8e66833f0094042805f0a9a152c2a784110816103c709819f16022b6458c8b1501eb0bb411c89370176132c2ae859f0c3616f407a81549c2705d40bb8b06833f021402f819f0176384c720823915e539067098ad2833f384c205839d033e2bca709c1df02a7379c0a941cd839a02ea6e1c2371b9d054e0a98b050a9a370c1f884910a9a152c7098a4f1652100c1ff8e751cc5384e1f881a09b87370c0a98df3004a15342a584091c8a29845658b1d097e286c2648e129b87054c6e181a1164d370e0a98e81164f2c8c52ec55f16490a96176893701ef0554265855d01eb03dc07a851c82a7054c15283f11be50a961528ac502a615342488025010a1034208840916022ab458184bf06863acc74e85f50cbb186c30042a5854a0fc41fa83f907e606846de42a582a61534152849085df023c1e442a582ea054c012808500be103420884091cd202ec2cf861b0c020a945638ac9159e0d0c75142a5810a05d402f80bb0b3e186c30085d90812103401282a5073a0d1458a8a5d076a132456c42a5810a05d402f80bb0b3e186c30085d90b3a18642c28411081a10240658025054a2c5452e8dc307610a96042817500be02ec2cf861b0b7a167430c8585004a15342a782a505da055449a80eb000a03cc25f80751ce22a4a152c08502ea0a945714153804a021402f854d0a9619741778b0b02a62c1c580817700da101c58181a11cd22ab405d859f0c3618047208e9c961715342a583f707e638aa0a9c2ef0cba06847348e630a961534203808502ea017c05d859f0c3618040128153074e2c2c7528ea102ea0214012859f0c3616f4176815501d601b474f8e7b164d2c2e0368e4082a7152c2a684070b3e186c30085bd0b3a18642c28175004a021402f8e891d4a0bb40a9815502ce001403a812b1d422bf40748e648693017c05d859d0c32161403b80071ba10d1e074818e85df1974012808500be15342a583f116162c1c5808177080e103c5818e69155a02ec2cf861b0b7a180474e8015068e0d240aa82ef15a93a767428ad496170fc432e8025010a017c2a6854b02ea2c2c73480bb0b3e186c3008e63080e2c4c74e8e771d433a147504e9d8cba017c0128b0b1cc6032c19d83909627167c30d85d90b7a05d40428dbd15c60ebc5894e938abe2b3a589c59f0c3618042de817507e2030c0638025010a36f457183b105da0f3c1e883d302a62c4c532816700ae02a2744c59d0c3216146e14e6586660632731cb190abe2c6a585c17507e20214205840f162a2b1c11e80bb0b3e186c2de85d90c0229741d883af15b1297611e80c3018e02141e783d107a62c2c52e805715b2398c055465d810a017c1fa839d1cca0684734865d160e05dc05d85a10c2e17dc744465d9cca068473483f5004a02140a4805f0a9a14ac28f854b02ea02ec2cf861b0b7a3a4c04783cd005600d432e8129024604dc15d4e938b42185c2fb859f0c3618041bf83f5004a02147498eb51d3a098425f8ea39d0a2afa74ec025073a15342a78ae31d2b0bb448b4e9386863a8a744c37f070a0e2419d83431c1609845904e65873a0fd4042805f1cca2c1c56281771d022ab473484bf0176168430b85f707113a060668a869ccb0fd41bf808500be05d47328e69082602ec2d086170bee167c30d85bd0b3a1864303858502ea030c063839d07ea0094042805f0a9a152c1c2833b001200541e5807502a20f3c0958167084a124c0c74e7b8272048a732c40b02ea0e741fa808500be067c05d82391cbb08f455f419f80be167c2d0861b0c2e16f42fb838502ea00940428015068605541768ada804b067c75d80249cb302ec70d81169c77152c584c24d0a050096012854d161212422acc0bb0b3a168430c86170b0a17dc2ac83849c63379c5824e0b8a9a152c6fec08f07992c260cf8025081a10445848b01001603342a7819f004a10347608b09833e00942088b09160a002c066854f033e2c24582831d06562be2584c19f004a1044556840907e2120c042805f0a96153c6fe823b1612382c32c8b0315ce) (ReplayFast.packedGroup 6 0xebe2af83ae8b6f15342a7808d02ca03ac6e4800502c6017c04483ff09922afc5338a7f025a0a9c08a85b70c2a168c05d80d31243380452a4919800a05f42a6854f011a05940758dc900be2b8c5948921010e293c2db86150b46246405d493d84ba1534248858304ba00142a6854b12ea023c1e680351b6224f24bac58306fe39a400281631ca6297475280871c6615342a7808d02ca03ac6e4800502fa2a4c56782a704b624660698a64921315342a7890889f700147434345810e096a12ec25d068a00140b18e4508122c742648adc868b160c593825d83c6001412e834502fa160c73484fa868b00140b183450f92102456c84c9162913ee06d83f1018e017c2a6854b0a9e24646e4816501d613ec1d4840712ea2b1c5448a6f010e0a9c0968e1689f70fc4002816300be1bac04380bb0b42185c2da892109922b2454584fb14e1248602f8a9314ee13ec56746eb87e2017c0378adb157e29fc04482a70176386c3754919800a058c2a6854b15462aac2038d7684bb160c49081e3015b153c063854d02ca03ac6e4800502c602b4204825d0b0305e45498a8b0857132453f425d9c4e036c1f8800502c6017c2158a61010e02ec2d086170b6a097402f84bf152629dc27dc2a70b0110ae06d83f100be10ac5908ac915b62a2c27d8a70815b37241bf854f018e15340b280eb01b60fc4002817d082602b448c4a659c02299248cc00502fa389c02f8b2915c22b345488a7509f7021c0ce82a7025a13ea056ce2701b600140b1805f1232298404380bb0b3a168430c86170c0e17dc57f8a93015a2b3a530cae3097e2afa48cce2701b6017c7338087123124860028aab02c635dc204892094bb001449e49198176168430b85f71d6124260468165004e1a5e07480ce8d1f3a2c539468d807e04b403945a58be616122c1c247150d05f60bc817d15223724554442b80be02242c18eb281eb2b14556854d0a962c0425f8a1a800b0014012c0db01b22bb40fc8af8800b03d4012800b000a00942a583f11611009600283f10a9a00947368491160d009621582ed0a9e00942a6892a897b38b448443af8a9a152c71542a9859e0aea002c0f5097a002c25e83af000a153c1268321085608bc15482a3010a2b2c15b8a8d01e605cc12d42a9875e10ac11784bd0a9e093419082a3000a021402f854b1b9e174c30785a5017605dc1548502897b001425e808500be0ebc07a8e6f0176167c30d85bd15ba2c140028025010a0bb40aa80ef14e5097612e8ace897b05d4582442b800a2b721d7c0f515da001600283f507f20fcc58588451b790e2617682a71151054e2a6854b1c09001607a81530016054c00280250a9a10ac25e8389075e157c58c43af82a63a44042805f004a0014215838902ea02ec2cf861b0c0217642de859d0c3216140a4854d0a9e0eba25ec42b02a600140128e91071205d425e43898a9a152c5568b0115aa14242038388897b021402f80bb0b3e186c30085d90b7a167430c858502a6001401281490a9a153c346840d09791a362a6854f16362b6428482ed127112f6346855f075f36f45718deb075e1a3c49c841d076110ae07a8153000a2b9c5748af1085637cc48c442b81ea103448c419f95d2103c71d41539d023a9a05ac0cd0a01001607a80250a9a152c0a980050cb202d452e819f158212fc2788a1a800b00142a6869702a63a4401280f5097a00141ce808500be15342a580bb0b3a167c30c861b0c0e18042158aad15aa142472086dd084e3a34581442b82a63a44042805f0176167c30d85bd0b3a18643038585004a03d425e8005073a10ac176868e8857153457185090856157c249848d15c12976284819e92872bc448cc55f15dd054e753800581ea00942a6854b000a3a0432c84bd02a605d47098aad15aa102428483899606132450f4153804a03d40028e810cb212f4748839d010a017c2a6854b017616742cf85a10c32186c30b85850b7a17dc0a9868f05da2ab42848a1f09ee0e22347c025010a017c73844bd8a9a152c2a78ab51cea2bc20a9c54d0a962b545688ae30a12287c2af84f715c23acc48c4005873a03d40128e810d1e00140ba8aad033e14240a98ae6833f15342a58a1f09ee28720a9c05f1582054c25f8e10800b03d4740800b01ea3a04347819f010a017c05d837f073a29740028acd158a2b3c20482ed097a09844a14a5d81ea1a3c0028e9315890016042805f0176167c30d85bd0b3a18642c2802502920d2403b84bf000a2ab46f581548d1f39a472380b4833f03d40a4839d1d020dfc7038ae282a703342a78321054638d456040f582a6090c07a83f1033e29745868a61155a0ffc3474a61949e0094587868c94bb067c1f883fb0d1f370458e419f87e20fd41fc83f31ad236f207ac19f01ea05d471840f59bce03d40cf8153048600943478b0d160a2974731468f94c21a3c58b8b050abe1a3258bcb250d1f103c58b40f59bce067c0a98243010a017c07a8b0d1d2202ec5828e7d02a6090c0cf80f5161a297207ac19f010a017c07a82a91d2202ec582859f0c3618040cf82a902a600940428e650d1e10247228e4116390aa62088b2281eb067c012805f01ea2c140cf8a5c81eb02142a6854b0a9e102c58e8b0501ea2b720cfc54d033e0aa46f386978922384a154cde7033e054c34b82a91ad2398c58387c91601)))) (q (q (ReplayFast.packedGroup 6 0xbb45898e9b0342067c56441a18a9e3a6c2358acd033f0a9c45341538a56147c16180050a9a153c51c8a33148235bc1c440f78a56147c1618ad515b62afc53f82a70a9a02dc570846b11c502b60a980ad1d0e07ec002854d0a96153c51c8a41148a293417684c9126e35bc3e484c7148502b60d08005015a095c51a40ad8822001407b80ad04ae292a07bc00504ae2912056c40f1c6e0fc40a980ad1c1e03dc30d859f0bea173405d819f04af04d4034852b0a3e049c0fb82ba833f11ac2078e3708220fc403480050a9a15442a78a391482291c52182ed0686067c49984a30272395c09340f788d6103c20883f1018e03a42a8860101ee04d412b8b0516020d0c1d883cf07a6296c02780ab1af609ac251819484af16f4235854d0a96153c15240f78bb216f42358005147229040ce82ed01ee08320cfc4230709054e0028a3b03ee2b4a056c0ad047208dc56240ad9cba2b52012c1fb148100160128de704ae009455b80ad004a101c32c8153011a09240358de30a9e0c741908183019e104415b8005150205ec57740ad815a067c12bc025001600942a5824d0403102c281419f82a602b4012825d0015059630a85ae82a700942a584fb049a140205bc4110341001601280b7000a101c1a48658800b02dc047854d0a96153c0028165006a0f340668256800b02dc0568025000a2a5c54d823107fa002a05bc025016e09bc6f383c8816f00940a9854f04920c8415b82f30656378c0b384070cb238042158ab7016e0094002816314d22b4452b819f15da00fc0968201073a2aba215ca81045e29fa195c025000a2a64117869085e700940a9854f04920c74035805f0a9a0cac0468de302ca03ac0c180cf07e20bcc05d808701122b6a179c0250a9e092419082ad0546017c2d086170b6a0bcc558811485e700942a7824906420ab400282f2880f379c012432b804a054c2a7824906420ab40028a9c82a70094295851f02a609bc6e483c9150a38a419582be84df036401280050d21054e0128153045a09bc6e486d884df153c012822d063a001454b823104de2a6a12ec0251b92093436c4153804a054c70482579b921b640124153800a2a9454b815307e62a9a0a9c005154a0224012805f0a9e02ec2d084fb1532185c12685cf1cae0c82056c025000a14ac28f854f048a0c74190832b04ae0afa012c00500be15342a5854f04ba009454f8ae70b1202346e48165079200d407580ad1606101c1e683cb16020fc42058409079e2b547488aad160e021c0bd868d017502b600280250b122a7c536812d04ba0f247178163011202b45628ad50b96132455681531c9a05ec58383af882235a20a9c3f11ad102b60448005004a162454f8a6d025a378c0b3825d079238bc2b885870c36164c5828e0114b60f4c04b402584ba00142a68025015a01ac2e5834902a6152c2a68407011e0ea4002854f085636f45518165006a0f3420483ae8857152c2a6808f00be153c2c0842b02ca0f2401a80eb079a0f2c1f88409079e250c2c1868d0176021c04189208d1b017c2ce85a10c32185c30385b50d1a1a3c546468d873a175e28484268b07017c5718a9314ee2c94043803f025a175a215c00500be2a6c7078aab01b2100c05d85a10c2e17dc2158e0b06760d34550839907091606002805f1b922a6c7078aab01b2100c05d859d0c3216142158e0b006a0d345508043073239fa1a4c40b1ad102b62a68025000a02b40a9cdf102f902b612e8dcb0a961534012840707520014056815315462b1c06c8dc90b0502b612e80251b960ff42a5854d011e153c1a48165006a0f340568409164d0d266e583fd0752001402f8aab15362a5c728840301b210ac705834d15420e641a48e11001e072a215c40914b90ff62a5854d080e001402f840b1c1600d41a68db115422a6c5518e0f00860e6406c80770b0a18642ce80bb07ea2a9a012c00502c6009427d8dc90b02009427d854d04ba0f246e48e2700be0ff45458a7115b600fc09680871bba02ec1f88a4f09222c7a1fec02509f6153412e83c91b92389c02f8089085602ec1f883fd07fe3732215c00502c610ac02f859d0c32161437584c90d1a299a375c59d0c32161402f868d14ed10ae2158a928b072a242c18a6e8b6f11a428e4583854e04b46df43c99c023aaa012cea704ba001402f83f10822103c012817d079237242e58583162a2a245378089007e04b4701458384ba153c06680c70a9a0f240b280331b92032c2db85828b9738f47378ad08b6f14ac28f81d503ce0af22c1c54f018e153412e83c902ca03ac6e48005082205f401283f100be372c37580870176167430c85850b96160c5648a8b0b6e29c22e5c02515962a3453985b7825a15c22c1c34307e209746e58005082205f4012805f0a9e031c2a683c902ca372407586eb010e02ec2d086170bee0e741c243c9800a10440be8025081e0fc402f8a9b154a2a9c551823301120e741a18dec84bb00140b1805f0a9a152c2a7858304ba2a7c2c48aad011a0594717803514da04b41e48087047613245818407079a2c041f88409004a2c14583839d02f6172a1e4cad504bb160c2a685530a9609742db8243121213ec04783c9079a3adc72545b784ba00142a6854b0a9e24f42db808f080e0f34551803502c916de49e85831cd209742a684fb092200140be89190b6e) (q (ReplayFast.packedGroup 6 0x153c18042fb8a9e0bea1d6c08d1ac50586046816082bf02340af439180da0e421c9c06d07250e3e1a98d848713014c6bd4349800a2932195c00514950bce0028a4885d7001452142e9800a2902152c7f5041109f629d851c84df12bc01c412580d20492134c0d90ae1049e0348126824301a409a812084cb387c2ec426189d20f9a12ec027006a0e3a12bc4a10aad093e24e818e83cb1274247417d9b16123a0b1c0c3091d050627382268247183c2f340f7999e0a9c63c40b782f236fa03fc5e90c0900960be8af7004a05f4579402580fe380404481490a56147c6e4817d057a058c2a88025067203dc25e83ad0756048c2e58a8300c205e40a081db0af22acc5358a590096035405b4141804a05f4572412380fe0524295851f1b9205f415e81630aa2009419c8e010aa6048c1f5814082fb009403f8dc9000a05f45228b0315d62a2c0f281f11b9601845648ab9054e06640e485d30c1e16647008de314be059c0fbc08301aa085c023809482fb07f40be41a1803215fc2e9417d800a290407bc0891bc6059c7008dc9000a28f4519857d145e28c4119806102f2011407b80950b26186c2cf8257148d03de002821314750096002802503be078451f402580fe3724002852b0a3e0b0c0128e010292058c6e480f703f6054a07bc33303ee03da0a0c1410979048e0918a8282a7001451f40f7897a00142a98a39148a28cc15383ab07d603da0a0c3ab01ed048e1538ac281ef054c45a407f800a01fc07b8a3503ca2a7207bc07f000a03dc03f81e902820bb4091807f000a05f40d0824f03b228fa127c005147a15342a9854f146e089413741a1800a0ebc6b7417d800a28f452281a1149905066ff807e824701fc0f0800503be28fa07bca4103ca2bca05dca51041901fe03f8a9d000a07f451a407f80fe02b6002827c80ff0214056800502ea372c0be80f7148a2b245758b21163a018c1fc80dd0a1202ec2ce86190bbe048c13080e500ce01fa091c7cb15d503de0be80ad0a9a03dc2418dcb02ea0214295851f024609941ff82a502820aec127825d04d22b0c57c83ab00c6037428482570b3a18643038429084e124c24b848d0736103457a425d84ba153c488830d118109762848af8828302b40be8123000a097451c806701ca050403fc18d15be01fa12ec08502ea02b46e5817d01ee048c13283ff054a09740fe806307fe0014295851f0a9e383452380bb0a12168430b85f705d2038417582c314660a9c18388b085d70014523806307fe1f2409b8a43032a0d0c25f8387093a0e6c52442e9800a291c2a9854f145e0fac1e9830712450a961528ae482a70c1c0a9426585d22bf2091c5511b9605d404283230672048c1ff82a504bb07f40028a391c1a291c03180bb0a1209920d0c0050a96153c51d8a4705da13243f24123864600145268af1164a07c41f980dd157a09741088ae281ef00140d080f702fa02b400281230abe292c0fe8afa8247372c0ba8085000a14ac28f8a4d159e2ca4033806308d6093c25e814103e20a8c1618abd1b0206640b381c90ba6183c2e1815101d6048a07bc551015a03dc19c42e9800a07f452642a5800a07f451e40f782fa07f407b426f84221fc212ecacf00c6371a0e5c0630395068652281fd15ed05f60568dcb02ea02140be8ac915b6018c0ce82ed03420014522804f04ba09860a08af684bb0394103c06700fd068656d8aeb0aa6153c1138a5f0426035410385d90c36167c05d8b1d07d61fb420a87ea833f168c05d417d815a15342a9817d033e2afc176825d0822123413081a1044a07c4561426195822afc56585530a9e089c1f58a5307a6084c3f6425d957e0bb412e8acc833f02b40be8845033d095e1f986128343013c07280671caa060403f419f80c6372c0ba819f03420bb40ce825d16460fcc12b425d88d62c4a12bc0e5010a2bbc06e80bb0b3e186c2de85d9040e083c72a816714ea03bc0a741a195c211ac0fe824e833f15342a9854f044e0fac0cf82ed04ae06845768b23042611ac3f842578aa6089c2a6854f14ae298c23587f10af207c4127c52b0a3e154415d8339097906862a6854f07a61fb448e821308d62bba0cfc553044e1534295851f0a9e2b4452a8ae115ba11ac1e98811123a15e418681f1057623420becdcb02ea02140028a39148e28ec51e806301ba0fcc176819d0176167c30d85bd0bb2081c1078213042228bc51b808b00aa038451880a701de059c0a741538a9a152c2a788af11520eac45240f7800a29342af8a4a81eb006474b8594816f36ec04c40ad8a96153c05680b71d0e05d47098b03158a2b5455687c909922c0407a84bf029a250205bc0f7153e02dc0be40f7816e384a056c005015a03dc7438153034200942a6819f1642157c6d68b1e833f14ac28f819e83430014012851f01ee054c743852b015a0b0c2a782ed03422b245458b2104c20a9c45641a182a603dc743852b0a3e02b40cfc2c305da07ec002854b0a9e28e45198def1499054e07b8e870a56147c05682c30a9a2b5456d8abf14fe2b8c15381531b5a39da0a9cae30a9a152c2a78ad914c222b4478890305d611b42ad824e81ef14ac28f80ad058603dc54f8aa515322a5c53c82a702c6132c2a6854f016e2aa445388e30aba0ba42db40f7815a03dc295851f058602dc0a9819f03ee2bca0cfc0b70a9e) (ReplayFast.packedGroup 6 0x89a356c30b064d1a2602b80ae8cef0ce432ac2510a1919166628ccf0992335a049c093011609ac0df82228c5f06fc15042f18ad611842a440938d1219dc3178655030e1914170856d05e2052c049854915421ab410286d28d5b023464a4093811a022c5f8809308ba2afc35642f185c215b418682f1040a1b4c55086c50a912a8606380c5011e148455c46c58d8a023c046849d08290bc613d82f08d9709ec35dc30d15411aae10b8bfa8c5f0b8456386ab158a1b2c35d849708ae05fc3174ac5818e022c04686270caa122460c8ca519d60bb41098d11065e33e2355cac705c21aac3138ac50c891aae3558644958b031c04686c509122b12355c2e1011600c400e86550d761aac55f86ad01260d941bb8c0e958f023c0468483082a2b1a564c41d0a152b1e36284850d952b160a58ca4958310842854abf811e022c018801d06f60fa255bc08f011600c400e84e5156d29b61868a6c957b0dac25a4ab98a0a0f2255bc37b07d92ace13a8ab2956b09d414b4ab3820e0a5a335c1b114f91906047808b07d518ae045808d02e1189e047808d1565189631286410c4e043431546418212041c33546258c4a18dc0858640956710c42034ab1895212da557c19d09012ab61828326955700b40944aa9885e1102553cdb502292a9602b80aa954713dc6d94aa1840a0bc254fc199036d2a7662683a3188d2a6e2078392953301441034a9786d212ea549c4a909712a4602c8616951b023417f432584b20c92545cbdf02622f1a544c3c909ca0f12543c0e117b916d626485b4950b00f41e9809694e7011c539459f8b3e1652541ca950129179e02685e69503139423d4a7f81b201ca53cc0ff1b5d29de0308e58829f05cc0a78e19022d0996117825f04ca200a53ac22f033608441044a7387a6085c04c8e2104c529c607c812894df0c0c17d4a6d840a13c46774311862229a614382fa94cf129c25b4a6585ba0a72531c1bf0535298616b829c94bf15ac2ab4a5d89e2158a52dc085011211ca52cc4110a09295e2b582e30a91294e2a6855694a3020c043837d8362086a1bac37500460df2527c4310899293614082fe949710c42274a49860e0bd2523c083010e0862522c2d70541134627884d094870efc1fe4a4182b611b2239c48508e511d6042808908e928fe1af84b4947b10c41fe421984b2086251dc10d02d928e60448083146528de044808709a528d613583389467107c1ed4a31810a020c0b544d38952134a23ac42f08e928be03185fb1c863754724800f039525d604483ff0a01250e0458eae927b015c05449379cb617d2499c0db01a603646044923870e169403b491d923a2e141208b90923b08d41198bac9233013c054412181f20482488c0f902bd242627483ec88ef11dc1d6490382f20a9c08a48c181ae01241eb80988203057c6f0810107f916d6108819b0b6909be258826e916b119c24448b188ce1242457c4b30a65229e453812d0266323a453cc2d02623182452c35706aa14ca422c0870472363205dc08704720bb405d47f5854e03b423f8ddf022903de07b8d0a866f0cdc2ab47ed803e38523f2c03d07460f5c03a87cb952a025a3e4c13703191bae272842a8db30a8c092469380d2033a348c4a709711a3e11d8e488d1b0bb40ba814e8cb30c7418f861b850e0bfa30cc33d0709185e2c4837a8c2b10442ec4613849a35fa308c40d0725183e04a810f0a061652306c34b0c0f10341c64593842a164a302c3d7012d180609b81268bff045c6c480188bef030418e45f1826e38fa2f5c2210aad17a608b85b10b5102e628080b88bcf10f408845d9849a14122e9c42b096207122e7c1a50389172e2ba80768b930cf41c345c38b020f322dec4e7044916de0b980f3022d16d61178e25041116be27285568b5b093406745a386060c9a2d0c2e706460c622cfc57500e516761a5837a8b27011c0cd80950d260822152c0870422066c152458986a20d3c299458380aa08841f280aa88fb01cc6da847c8b03093418f457f84ea0a522bec23101aa011c10b857c87b30d9c160c41d07b104762e88d8902390ae615c852505810a9611782a48afb020c711457b80c637420e6c063039915e60328e108aef036c6ed457381123902157c23d055d15c60418aae8adf0fd475a455d81062c422adc2371be901de02f807680e7017c039407980be01e203ac05f00e9053e042814e8393018c0e440998106026204dc08301350826043820882a302140a84155810a05521c3c065070d02560418094876702241d9438580ca0e121c5c0650715073e03181ce823b018408e411780c2045a08cc0610231046e030811a822b018408a43b181120ec21dac0890769025e0418096841b021c10643b781120eda105c0870415132e30b84ca8a07185c2d645018c3239ca240c619090113ee30c861089c718642ff44e18bd2183226fc5e90be1131e30d84c689bb186c2f544db8c36172200cc57b0031132e2bb8018898f15cc00c44818ade0062187c2ed02ea08e4187447f80c6370a23ec0f300c237e21e2c08f078902be04580ae8157022c05543c7811e0f1a1e5c08f079511ee2a584dc83ab01ac0ea446d8a9a11f2215c54b09c110562a6847e880f153424043fd8a9a11ea094c069025102a604580a8814f022c05343cd8a96137a1e4c54b09c50ebe2a584da8603))) (q (q (ReplayFast.packedGroup 6 0x2e6c04c83f5072a2e54175817b06ee2e0c19b85b31b562c2c0338069169e03b40358b71017e10ec0888167082e064c19782b917260a9c33a441788be18b21bbc06700d22d3c0358b710462037458942eb8296019c175869c866f052c033869d165201a45a780ed04d20bae5cf849d0d8d095e02581ef16c907ae035806716e201740f58b7e8297052c06c8099073a33d434e806d01320e74591814b01a630540338153019202fc17583e5066e09c405282571ae90bae015801b06f1052e594803f00e616142d8858701320e74594806b00d2052c34e8c7b19a203b44818d0d06ee0bac24e82691a5d0bae5948099073a396c01f802b00360de401383cf07be0f8460a809702ce05a46ba8ca106620baa1bbcb2901320e740348c7b01da01ac6688587007e0174694834303d6339a134c17b022d052e04c839d16410266036814b013209a45878d2085d72b440af4269965201a4036809918ee052c096803f1a42036c630809902962ca4034806d18ee04b407683771a42036c134849d1a4a05ec1fb85e90942019c175841719e60cbc20c8556882f01b40358ccd00ba08c435c4269829602640368b2900d231dc0968d2101b601ac666805d082e34940bd83f70c4633cc11882690b0a1ae6280808719c9188e04c814b165201a40368c77025a03b401f8d2101b6105c692817b07ee17a405f832f0326059c585843b15dd17a6034806d18ee01ac666805d0572342411e82a70c3e385a20bc377019607921bbc14b165201a4036809918ee04b403381470c5902660a5806d03f2151c5c28547082e2ca40a5803f0056006c06c86d5025a03b404c8b01046209a42c3858d1b5617941bd80bf003610ec0888167014e083c12f832305ca0632127c0bf0056006c054837702ce093a04cc6d5025a036401f806d160209a42c38e5b03e6026460f83a718410266015801b01320f3c1bc409980da02646168213195912260bd8114882f052c0368b29082e0514244812d0c59127e12c8328891301b40348af71915106606480bf0056006c13884e906f1105e20b83a7074a353a20bcd5107463552157c179164d093e21d8110829701b40338b2902962e5a0f5c087033a131a0a5c06d00ce052c5dc806916a603b41278bb71636019c036806916a60cb45d2817900d62dd41998b8904620a9c0f580dd082e096c157808316be05bc59b4417882e1064371424f80ce01b40348b5301da052c5dc81eb030e12745db8bbb0c462d24033806d00d22d4c0bd83f700d62dd4064823101ba096c15182a7063e2e920f5c14500d601b40338b7500d22d4c05f824f031a2eec199832d02f62e245d28bb70462037415383f70c46096a0a5c06700da052c21d843d16162eba0a5c06700da01a45a9812f004e33740f58b3702962d7c0b781608297019c036806916a604bc66e81eb166e114c07682eb019602fc00d8173022e16cc6fb849f0152029c27486430d721b04228814b15b22ed456a855709122eea24fc06700da01a45a9812f01da05cc08b85b31b5637dc0f58b370196059c0888151009a012c5d78b6715b22ed42358bbb017e160c033806d05d6032c2ab8489893e12220f5c06700da01a45a980ed03d62d7c0b985e9192907ae022806700da01a45a980ed004e05840b381110b52140c2d88595022e02cc04a81eb170133762298a4f0d71325602281690221323e59f8b0a991301b40338b97172a0e545cd41eb842608545c481eb16cd31e6118823716f931862c28072985b085c04c4b4585460732594cb290a8e2d1260cc199039130261028d5e898313cc2604bad89e60c2c6d94b4d968231241ce8c4c968b31345a28067073a2d025a2c06d18912ca60368b29168a317c1d38c5c968b0e7c1ce8c62965301b40338b2916891a76036869d169a0e7c1ce8d2c853306c414c4ad7846e2b5a5c2cd01074e340a5a6cd23074e348236ac06d00d232341d38c8a8d3b01b40338b97173a0e6c5cd46538daa1a7412c8652969307e45c44b0180da01ac66f8b0119b92cfe527849096532d241cd8b46964f08f46ec4b1b817e2c6a592c03d1c052c8e6908b218732345a58fc59f012d123623c848c963b13a405283ee963705140ca4b1986860ec258bc42f087d2c560d884ba8c43019c04180890c422cd41f08b989627188c53b467f961e2e5a33dc67f0cf52c4605f812b0329248e00b800712452bde1d18c8891f323e415046c78d4e2bdc36384210da919fe210867e961f0e741d18d12961b24dc04b4b0b8056006c1bd4b078216111a582c06d00ce2f0c1ce8d58960301b4035806707360e9c5ba4af795ee0b9458080bf03292c0e5a6812f167d2c061708af795ee34ba57fc53709e6158257bc0cb091d047608e81ce95eb04b463d4af3973e31fc0968c5095e30c2c6cc4aef82222bb66dc80728af315e40e54aeb827a3852574c33d072e0e12573c19915cb08fc0e545cb884a172c3054ae3809e037c1034ae1804600ac01880371ac2112a56ecd8707192b6e207838c95b30f841a683c495ab11ac0aa4ad380c205ec2d547ad86b614ca38cc0fd02511bf638c8ad30dfa042c3d64ad3820e04343b047198e321e4c084887e95a3153c2ab4acf8a7a0b442a4444386d2110c28b84b8959b0da4565c4a909692b1e1b384b4958b11bc28b84cc8da7129c25a446f890a11ba362c4e9014a) (ReplayFast.packedGroup 6 0x322a465c1b10a330a5428c84b690df12a4267480b9196202c3d6886e9b7f0da458b4dbd82162ad26ddc58906f136e6275855688b7116c4c24dab9b5626426dac15b05fd36c607e81249b5b0b1c14e4dab88b21daa22dc45b0eb90f6e18f83da9b4f359c02b81709b1b13c44224d858a6e26526bfc4f30a1935de29c8d7589e215826b7c4f10acd35a620483c69acf05c407080aa9ac7322c17d4d0b811a0314681c31f05f9340663e8cd3173a33dc6278d0f016f08f4153812d01b202da66fce1505711a9e00186a699bb12b427784ce995b121444348a190f2225c63088a0992b023417e4c8f817a0652645c28d051e00e2644c17101c2065263cc4070812123a630c3ab08dd29be27b8a6f1b652ba627885610ace14541818ae908e130b6279850a977b0c0c5344bb588c211425c2c5130ac52e06276850c8a1f09642874b7b84b214325afc41f0a212d260d88a66965320d450b87ad11e52c8e2428564963706c4419446f890a11bc239851502921594589c30305f92c4629782fa9617041c0b64b0588622c0602c844e95ef153c143853d0a652bd618f82fa95df0dac1b4898095d711541b4843e95d3052417e40a781c2029a221c45908852b9608586f695b306c414a469183621a4256ac1b115611eb60d8857e86b30d643d64ac5821a111254fc3031b4d0d6e1ad84b28a3706b425d44458a36111254bc41b09352a262b58ad0950735842264a7f8a86155a528c0c3032528de1b9844e93df13dc50a49239b5e05c248cc3030ac9211629c87f58616158a3f2c10d04a51bd618185628ddf10bc222427d894e09d413e46d58daa27c2373ca21152e2792371ca9d16811b5627989ec8d8f13c427b89ee8d8312144e7467388ae19ca35cc48513e91ace086810b0de91aa602c837a8173037405c43ef80b20fba34ec4f31b6519ee1b48a928ceb108424d467388aa1d22338c10d088d1106220851b8a360a5a2e5c0db0b9519be0ba8844817705d405d44c18a6e1302336c3670da519960bc87f48cc7011c616465b89e22b12329c17715a9190e0208a9e8c0b035c302414f848a1a5a079c0f3029d15ce06b87e48ae30fec2b942f1807a15c2165c3f305950b8e17182f08c3f03e4575455d81a615721edc28105f5086e30f83db0dd21374273865f0362086a316c0550389086e04180870436197a311c2ef078e10c41a6844e882f12fc20b46218a620bfa30fc3db0dde0f6c51b86e88af306c425b43db89ba15e4044808307b61aa230ec6b509a21ada2bcc5790d66139437486e70bd3022404384d08af329442f484e709d215e22f4c65109ca17a2305c287057517a651b865a8af328dc35a44dd8af213722f0c45d0a9115e604480830cc619cc1edc41d07b513fe22585230a91137633284e50ce228dc337448d951211ea20cc531057d105e491857886ef299c25b84a913990cde27984f11345095e01e8256866b377c08d4333833208f40e4432d81be2462175c43108d90b2e19f83d107610b0e17f832084af034c5418072849f102424641eb89ca12bc1de83ae829700fc53f40b5816a13fa07ac4f30ac5032e02b80a681930e841eb804901ae0fd419e8ae90bea390c26e860b06da115c21240bf80a6081a04cc0230719019e13a851c805712fc572400380d20264001802b00ce0e7c1ce8c9080cf01a40338b5907362d5a035c5690aad01760b780a88007000c015c54701e9006e015801b07be0de2001cb29000604b402e40039652000c097805d81ea0b943164003817e03d404c8b2900ce2efc1ca83f5176607ac0358257019203b4033805d022a385c2d980830112000c6d58b3d177a0f8412740c980ce02645df83951766032c0bd8c8f160901ae0338099177e03d459480ed017e0fd40a5806b16f6032415182a7063e2eaa0f5c06b00ce2dec11881ea84af019c06e81eb83f22e3a0a5c06b00ce2dec02e8333065a2e3c5d5823101ba0a9c0bc8e170c3a0b2c30f40bf80ce026405f8bb3072a2efa05fc067025601ac5bd80f5017e2efc0a58195065a2eac153806b00d22c2c226867b0a4614c4161414b81ea032c0a58335191e128a0a5c06701ea00ac00d814b0aaa07e45858b8f089a0de46b386528297019c17980f50a8a155a07acb2900ce052c07a81eb025a04bc5ce41eb81ea02640348067169e0e7c63e40f59652052c033809900d203d45a7839d15e903d6594814b025a3224033814b165204b40a9806b173607ac07a8b110942155c20c81fe81eb01ac033814b165204b45b88b9b03d62d940cc83370056006c12b80f506f1095e033814b165204b45cd81eb030e0a8432181070cd903d60a58b29025a0f3c31080ed0256026405f806700ba063c0b3825707ca0f7c59a8b9901ae025c1a180f483d7052c58581eb08ba2c420f5c01b0056052c594812d06f2019c1758b3501ae026419b806b16e203b4191837707be2e640f78b7f18f20d0c0f58b830426178412f437780ce054c6b6825780d6019c0a58b29025a2dc40a9806904ae155a175c06b00ce052c594812d16e204ac0a980bf00d20baa19bc06b00ce052c594812d16e204ac0a980bf00d20114026804b166a2e545b282eb8b06155c5cd84a1032a095e19882b917260a9c33d414b81322ca4034806702962d3c0768b9b07ea0bac0bd83771706095c033814b165201a45a780ed0d3a)) (q (ReplayFast.packedGroup 6 0x3741fb8dc69b7f01644bb45d781ba175a6ccc05f1d1d35de1fd834307090cc619885569aeb334c1538d0e9adf036403b42cf859e0ae21d7c3a9075d342e2978521057d0aae5b884bf172d09ee13d830505550cce273847a834306640d0833292130294484466381aa198a681c53d0ad20b4c6424cf180c2385a671c24704e132be1d1804300e932ae14182de990b118c2a44c61850a0a7262bc2470d2d2d7e6278b9d025a31f2594c3070ac50fb6045808f07d9047e08f82be8cb3023406286591929037e06f80aa95d314bc29082bc8e3f0c1c38f4ad9886210d46d74a93851636ba534c5f703291aae67186ab195529966838d1b0abe34724bbc08f12ed1f5e18583070fad28fe247841493f3091c23d49bd99e2303410b8cb28c0b0124302498385020a724bbc34d0071045e076811692d7385415f4919860e0c9a47dcd69080d20f641e8c5691d70a0c14e48a3860e228a46fc03f00e9231e15f88bf81fa14ca44cccf719760844674486d90da34ba141c283050a00e2441c289051600e2360c6c113a121b6698855f1a19215e05283ea90a714c415d484d860e398241ec83d19092126096847c907b04b45d546739ba21daa22dc67308b5208629e8820906b030c0ca482185160aea05dc19d01751f86183869c8a23107428846278836189a327c849061a215a313c36508aa354a10ec313019d006e41a801b043a114c436457986be12ea00dc21d0af2189c229864f003614c42258d0b1105006e234854f00d6006c2b488530945189e2bc821d08d2060446388168af31f8410e84530af2189c234856908a20d7c58a883c8c4f12a42298a3f08a1006e2188db50c4e202c00d844a8af311a43f0821d0af220840c088be904311a42b4845315aa213444c885e8af311a42b4845310422b542bc48bf917e1dc2463c70908b2202245fc459132d087623481870439189e2988a3702b6189a42ec3671629193e001864e9017056c203421d9016087442e88a18a62113242ec4690ad2202c567885c90db11a4431c569159d2176234856910160bfc251815b10a712440668af4907b218c44c8852901711a422e821c8cf7030418f46278a62189c6e484068a3b0d2c1c8442f848a0c7a10ec21d085e14722bcc85d1132212a217c579050e0a04410867b101610bc594480b91be11a233dc281111d10be217880a8af311a414382810af2237c33d88a1107a22fa33dc86d104a06c433d81b10afe231a46fc54f00d614c40ad840707c605c245fcb1706d22022450cdbf10d521b6566886c8af30a0440b84a90af221ea405c43f06d2202a44ccaf10906128a10ec21d0a3920d60c384688c3721c41b388688a3b11a42a784eb00d5087610e851d13ae36fc4cb451d843a147430d8dbf1331147630d8acd09e21474404461b93b213c428e8816843b11a40c3821c864b030c248421d843a29a41818db50c36209419289fa843b36d430d821d106a23cc50f87fd86160c9210ecdb50c361ff410e87ad108a13c441b421d8fbe23d40d884f104391ff63fe87df11ea13bc47847fd8c3629946c688968c3725b44b5861b0ff913be277851c910714c46e048219106237c3d68820907b09cc56c482d82b60c02413c371089d18860de81c30071186e278851d95621434108886e8a2b037428482351b8911be1b58369130511a623789fd08d211bc50044438216110a10ec21d1ba511a623786210a2a0c4430d89f3095223944448a030a7209d42788d770a3a11a46e9461b8a1e145623787e10a2a29a4181895f14060c94413451592be186c28a84f1108a23923f0c28114c9186e3f08d8d1079145647d87ad113111be28a8a0708de0c4428a8621117e1ae42b084f11411145623785150c420c4430d882d0f5a23aa30dc3111142186c41787ad11d9228618888250f5a238a28ac46f0a2a188465683111bb6158444784f111211456237850f85020b6414e42e385c6148c6ec446f8c4211bc28789f513723184503450f88de1884287851512ee246440789bd15aa22824bbc50f0c4225b45898af111c6168e2d18a688a2b143c2378515137e24666308a0e8a2b1454140850f0c422c4c5788dad11c5145628789770a2a11bc28789550756366c644814908e51456310896d0a1f11bc310891913f2143a238c51508e127e64fc861b105927e612c861b16be26f2287c62108de2464412850f09e227e2287c50f083e26d248cc95d0c3625923eec41f0935186e2428ae888af115c220c10b088108761d48259043a0244549835f07d111be310846f0ff620bc657882d09e22bc42b38bbd0fb911be23781490c42186c24f8b1315e227ec23888ed0a2a24645344b13890a27ea30dc9671b9e257423889650a2a35d2237c62108de1ae44b0861b117e2c4c2b2830b11fd2c4e35c88bf0aca0c2c2b084f1120122fe29c88e688df186c58986210916340c6ee88bf1b3206c42378d6f15e223aa6ccc621195e159429c87dc995f1214412446f9bba22fc6e18d9b03620bfc14681c51ade32bc57888e308de13242b34d6f890a15fc47148bf9b9e259c6b78d99117d35be6e78d6e9bbb186c5898d9b1bb632b42b24ddb8a7221326ecc4610899374624287689b9f12144ae4d0385fe0a1c6818dcd81820652310c15b0c4229060ad8c791481372e16985489b930eec6454dc3814205c26e0ca3706e2) (ReplayFast.packedGroup 6 0x97601a8390800f001c03b41cd9ade001e00381c8833f16fc376819d026f0a9c0e4400f806a07345f18d8f17a604dc00781cd17c6092c5e6819f179e11fc1518126833f003c0e68be304962f3403180f9179209345ea8bcf05da06741238bd11c5a067c066808503be03ac01a85cd0dda210c6fb8e49041a05541fd84c504c9073615885cd001e07345e88243179a2f3c0ce825d10e90ac607c8bc9001e07345e8824517aa2f3c1768243179a06740cf80cd03be03ac01a88431bee08340aa84c5099209962338dfd17b507360e68bd904bb003c066825c839b07345e687e91656017c07c8bc9001e09245ea8bcf05da38b406080eb080619bc0b3826506461f245e942659c5a099471341cd87fe38b40cf806301f22f2404281df1c92003c0668035071a2f6425f8c3d039a0a8c456419f801e033406080f9179200d4013802d02ee05d45f08bd50c261fa40a7824917c62cac5e88bcd071a2f6461a8bdc82772f7c20b8b2a8177390c6bb400f801e2f542f88bd2801f03e45e480eb0276067c2e0800f0822102c3298be0801f067c2e0813b027e03e45e4817505622f34075803517ca38842838bdb0176360c5e78467001d141e01a813b1c422b6c5ec813f01f22f2404281df02ea0ac45e6806317ca169c03f83430a0e131445883b69c4304ec09f80f917920ac45e6803501fa2f940cf85c101d62f84710865397b6194c1768bce9c432f2405d846d1bf902ee03184c501762f3a6c7cadb17b12f9656d8bd9168b0fd45ee419f827e03e45e4817505622f34031808503be067c71080f9179205d404281df05622f34031813f033e00b401383f1070f2a1c067413b827604fe7188bdc82772f8c6c783ff006a181c5ec8bd305622f3425f806301f22f2404281df02ea39242ba8e43168a049c095813b027e0e1c5954b4585622f3425f80f9179202140ef817516890ac6158803303a90ab60f18be483bf08b40198e3703aa38dc0ef8bd104660ab271bcbcd046e2f3a71ac17b02ee2f1c5e480f91c4b389470a4e338046081a718c0db1c3d0e1e03a8009070d38be1ca86189c5b036470f4e2b9ad62f62156c2ad17a9387e3f48b2a9b1f157c5f04ad786aa113a1ffc40307fe387a0efc1df17a5073e6b58bd6823b2f44009c1f917a5003e1768154801b05e403082a7001a392412d86ed0026073a006c00d001e047245fc50901ba08b41248bcd179e07c45e58ad71b1e310205cc509017103ee07d88be8b4304945e34363845e08441b185a1100538a628482629c4f2f4c0ec8bca9c4b04dc5e94e23950e38861fa83f31c3f2f6470dc38f17b5386609c8e148243066411880dd0822102c5f08bdb01120fd40328bdf1aee17ec7218dd51c9207240bd817705462f1c0908bc89c2f2f7c5e880dd008201dc2c285f317ca2f8c2058d7717b5384e0728a8716562f7c0208c689aa7004c0e44c6981b601da5efc39d07360e545958bdf07122f5a620c21104c50ac61588bd2855b0ab45e941f1986a07c261ec4bf0806390c3768387002e00aa61ac0dd047e0e7420b4be98422156a0f8cb2b03e22f4a300c60117a52f965e8823501ba0e7420b88bd979a22ee0f38bd2915b049c5e9813f827604fc595839f17bd21d60158bd88fd307f45e947d98fb22ecc1ce8d528fb30e541cc8bbe8faf30d461e821118811ebe3d788bb061a242a3d7c30b060e22aa3c1c8bd06160c1c45647818fae1f6418687e88e071c0c10a821117d11c0e5f2821318d11bc637887030f06042c3c04703820e04243e746f18e0e1bc408687028f2b1d5c304c10b10e908e60438238884f0f4421384c90c1219741d9442787a2109a390c01507091bfe37f87af02161e5238fc71f0e41384607f815e91470c2c4514e0d8042382e01b837a949b31346198c3f187603741324a3f818e023c0468a3e90df08144374239847233c2049ca4d01252df60d6822296c714141e64b31825a3112546c0c5151a0c72596cb3116c62cb41088b3296c7084c10a8b629573031c062808f15712d86063848e949b02345264b3196622d8410b8b7c9c1300dc01a82909c0f00d421b815f080d09e612280ce820b09e408282969c0b102c2ec470f81ca2a62379c70f0e4a0434379411981da04622d2c5a51aed380e0f183389c0308c40e54b0d81ae35dc1e98b0c9bff07540ff4df982f2045a657c0db195d1be638b86f9021a1d726f7c539061a158a62bc2e114692d4e15f88c71c29245e06c8e4e922703940c7490d8822315a255c05f00c201945a94029806e00bc01480211ac50d8e6f78e4e81bf013c06f41b9842e005c00485cd1cb6136c33181b909560d8c25a48538a46214a45ec90d061a22f220bc403082d0eae10289130756245a2b0c0d300ed11c624284710ac137d60958e149be7119c0b0425f842608bc12f4def9cbe097a6f5c23d0a01377e01e80748fef007c6ef47d58faa094c3fb4de7810e02145f74265833608441324ddf806a0de26eec037006a0a442c44ddb999a0a9c6844dd189be166a6e7c4e700d5372607c8e148af703940ca40118022005c2bd4d69869a35a2213c3f3084d371e02c81c49b8b04242234dc388120f126d6c54b09ca297a3e1c27f1b591ea63e187a88f8b13cc33b869c8f871f143e184f30caa370a33bc3030ced370e170856b0f860ce4181869d0f890b161628da49b83))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1cb8bb0839307242ef83a507422eda2efcd4f074e2eba0e4c1c91aa1172633f8d208a4f1174286c569094513d6290852f0a4e0ad212ac25509ea14322e2c4db08d117062308dca8b7f117422645ab9c2a340c094455b8e32113226dc4e915a109ee13d855b1abd07260e48d5483ef382c0e241b999da306c1098cfa836f020c02f80d3164904160cc8063042e011c04185cd0372396c26d84c703ee04140db445b88b636ac4e845a7810e29ea1dbc3b70e062f9a2d0c0e90329165e70488a48b270c1c3f5457183fe092612481d48ab30a6c29285488a0f1394568447f80920db46e8809688df32a465982a718d5100e237898d06ce26ca1ffc10702161e921dbc0910e06319c10b8c6e870f024410986aa870b03040c6436390ce0dac43443458dfe0d14084810d0e350d163b1810711010c9642689568633081466e42c389ce297a15ac8a507210ac642688b6855b139c114426593de285a131c4e90455097612e810902161e5a12ec7b1020e2212122c08f0812033a121c06100ca30aa106c555067107c6120859283bf31ec626812d173507661438a92839f2d7c0e78c2702662d3a0e7c131025e2d020e6c5230a620af20e4c7d907462ee20d3c5910b0a177c2ae8561083a098a0d0c35f075224220cfc4e7085505761df86ea829b00e46b0882680f71394274846880e313a442b406d8e3e0c2c1868730802f03b415381a080270fdc06b83d308d605442e285c100fe165c1d88009012d004602b8976801b02d4282840b0855001e45e8bd3000e08c40fc8bd0800f001c71188bd0fd22cac00b8bcb0332001c06880c1001a01b42c28dfb03920a8c00889a500262f441b18bce8023005c5e5819900da16146fd81c9000e03443f48b2b00be00440cf850080db005c5e587e91656010400380c3150e044c09f8e2b17ad005e0f98bd2801b001c006800701a21fa4595805f002e2f1c5ea8179033e392437685010b0a030c0a68bd700da2f341538b27039a01ec038813f1c5501b600b8bc717aa05e43f48b2b00be001c068819f0a0216140a68bd717a607640368bca829b001c3f48b2b02262a1a08ec49d049d01b600380c300d901ee543800680db384c715400d81d22f42003c00717b201ec006840d1c6a2f82006c00717b2047445d8bcd00f600345e3817917aa05cc5e4808d00da05ec5f0861317c62f742848bcf046238b40a6858d0bca31045e981f31795003645d8bcd001a04a4151814d0b0a37ec23f8bce829b2f740038bd90fd22cac08981ce80f72f7403d800717b2047445d8bcd04621fa45958e2d029a2f5c02183a31b32022470d414d800e2f641a5800707222f62089c043074631a203dc3ff17c6001c54d8bd8802f003471240118546003409581130b41001e5ee8bcf11762f343f48b2b023a08c41fa839d186a2f8c1bf8007001a06740088bd5049a01ec0ae8bc70d2602340478bc917b60d0c70c8b09002e13142ed8603041a05341db415d82f618545f0407b91762f3404383f50fd22cac1ce811d046238b402f8558802322ec5e6819d010e0fd43f48b2b073a04741188e2d00be00340ae85011c921614376807b039204ac153801082bb1fa4595839d023a22ec5e682311c5a00340bc8bc702ba07246fd85851bea01ea0aec179178e0a8c3004155841e098a09fc39d18d104ee095812482430fd41ca85c8800f2f645e68007179604845f18c351c3d001e11880651c620fc40f88be3081610445ed8be101120d0c5ef8ded001a05ec5e387e9165635dc2fd85fd1baa163c03d800702561b62090c2510242385c5954027834e0ad40ea4017846238b400685750dda01ec0e6812b0db22a2a008ce15178d003e1a58ada801b09745ec8b45004e00b40088be1001a005c5f18411019e2a1c12e8bd917be005c5f1801117c21fa4595800f178e077c030813f033e15640bc861517a9005e5ee825d17b2005c5e6813f03be1fa409d400d802e2f3412e8bd9001e2f1c0ef813f02aa2f8c25f800d17aa09145e888bf17b9055600b8bcd001e2f1c0ef80eb049a2f545e78179054e0d1200bc01117c205545e7824b17c6021c0ef824317a238b40078bc700c209245ea81790b4e01fc6eb8017179209745ec846708f215c45ed415580222f8400b8bc9001e2f1c0ef80eb004e00b4019813f02aa2f8c0cf841103aa033c151825b02f22f54192848f02ba062c18e415597ba07a4595825d055a2f62008c8bd027e09745ec815517c612fc0078bc702f6077c008415582aa2f440078bc702f6005c5e481df01d6091c09f819f14ee096c09582a3054e2f5419780e90632055c0c641559c3e38b40aa819f810e2f3a0aac00f178e077c0bd8bd301d629dc2a38a8a802328bc008838a802f055400b8be3004e00b4123813f0d2e005c5f1800f178e05cc042825d17b201840ef83f10816169c5ed8bdd0bfa0d0c5ef838482ab003c5e388bb179a067c1538bd505462f440aa8149006a007c013802d0642322c161419f97a2055412e8bd9004e00b40cf8bd11c5a09920cfc3f107ea0e1a0aace2d002e2f8c45d8bcd001e2f1c0b9825d17b2077c07580cd049a2f545e782a705da067c13281550802119c2488be0802f04fc12e8bd9080622ec5e684bf001e2f1c0b9808500c2077c2d585a71baa17f40158017071509960078bc7010a05cc07581df04b5) (q (ReplayFast.packedGroup 6 0x1b9c5168a2b0cca27c2373c4210dcd1dc64b2877108a6281a3b8c965141e265c3b886751401275e1b4843f887e145c25a47718ad60b643b889d6940f0b642b589d78a921eee292829c8ee311744eb87bb132e1dc45478a069527320463d850918e12a3e1b48dc48e7310c439c834d080d27a60ac803890af0d9c42b49c581b601d24d8c4791be123ee4f4829c8e7310c447d82ea8d6728c432643ff8d660ffc39c498b963a231c038476794562eb4513425d93da26c4336898a80d301a412e8766917710844e246a791761a9c3c64a8d90523024497444b87220d5422549e98a6227a23ecc54b0fb12a2e2b58c56904f10cc41341a781ae069a00bc063002d109e1f9842680ab08d402a4279811609e21c3c251070d004e0bb8012921b32544864a8798c20492541c367136129ee1b483670ea50a7e14f88271215246e1b483671235016e050805a94e7070c15049e9946e0a0a4adc125086a1132494c1c314891cfe395830b0e7d1ae635c89fc903b24a446d89e9103a30244ad49f793ee12144ff490b8542070c47547ff8ffe25c4365890a927f1b2c49f4a71850e29ba530c38f07d1290e17f8469075928be2a684310a6505160a28139057d27be22688bd06e6114215ec287057a0c024c8c4311321047e145811e9323153458285ce866b0cd4696418f9b6e063a4c7c98f090a26424e8c62b053d2416315829f089922ce16a862e9147228c48288b2938f0c6c4628d0f120b228c18689048207040c51b803884db099c13680ce8af315e420b49b3818606324d7ca4f089a10d449143d587aa26bc1e983d1181d26be68a83d718250f5660a8d2907aa345a4bbcddd06f1250e6e48c88927b129425a49379b76105a353c8bb15c9105e35384168b531a9c2d4429f8d4e0a7a38cc6a70e310916353824480231a9c00849118d4e36fa2d6c6a70b590536353814c84f31a9c13c490d8d4e358a484c6a7195523ae35388ea92071a9c48648c78d4e25da10ec6a7043923063538a8285071a9c14148838d4e220a34bc6a70d2d053e353814e917f1a9c4a146138d4e184a067c6a7019d00e63538038917b1a9c6b048bb821a042438848ad86d61d1215ecdc90579006e26d85070035228656a8808899f0814267487582021052434c4e914bd219e27480a50451067e588819e8c2b13941df861507990576521852d02b909be353826e90af0dac4a4484789ce155a07dc0fb1c29025611f80948fd70cf41b647e9865e0ae23ecc4e51ad91f26450829c8f63119c1e24263814a098a059c0b300e91c766ba8c7c8e03113c298829c8ccb129c1b484b48b030bfc17e852f050e160419943ad88620eb2310c46111422982307c0cd0641170629e85c08c030f4c2ae432d865a09861308a8e8b530234067458b995a222227cc4f9182a037460344f981aa035c67a421184222fca11cc0ed0471105e6b0844e866b34d42848cf6847305e411c41ed833e102c19941b782f637020d1cb31172501de03b8561007e001a09dc12d036d04de3008937118102e60bc82a7066a04da058c97f135e0da44e3409581a6105a03cc3d1099901a612e8701021a1c7202ac3f9017100660fa8b9a80073134001898300f22444650806905263694150829d15560a1402a8cf509f2075c60a8ce719a201140b4819d00c6006419d8620803303bc042801902ca04ec0874055854206fc6d2829d050a01e4092812b05423134001898312223284077829300aa3054673804502d20354109860e80f301e415081bf00a901e61508c4d18f6260c03c8cf503ae339c66880951bca1994686409583da077a03ccc15189a000c4c1829319ce01e40b48ca102be03fc14e407984260354626804518f603b404a85950a06043c095870f03bd01560018055014d000e15081f5053a0a141508167189a0a4c5cd805f007e068c63d81df01da043c2d481650b1601cc03c814b0162034c0018cf5182a075c0458ce719a21f2431041a39b4a29c414e82851b4a04ec6d28aab00d2313465080ef010a00fc02f829d050a0a840d181670526043c2d487b101a6036460a8cf500aa075c01c8cd119ce1f2619d8aae8f633134149803f02ce32840778aed021d1e96043822f1c91002669a8cbb1a5a348c0048cd28ec7021c0418bfe853f14c421984350c420a7a398c09116f91c7e5a1813118511c6e02c859c8e3306ec0e080388e070c2c18388468dff106c22a849a8ddb38446cb815e8ce30da433846d983c6088a349c199020a04da33fc5f70325171628385c4826f08f409b466f8776381a12fc0d504bd175e1fc85d68ca70fec58c42c38a960b0a300c3f51c5d0b6e16d862e8bf715ac54645f18a96373a2f1c0d31bbd158601e85608bab04d42bd45cd8106379a2b7c28b118d14561fc851482ab0354539413f86962b5a06fc0e112790176070805c808f38743768d53120500260238009182d011e0cc802b1bf61614023813f173a04140fd8cf68013066401585d50bfa12fc0908d190dda178c11f81ad038e15bc69583e1001233dc0ff80dd0a12055406f456f833200ac2ea85fd097e17c42e6806506863acc5ce856f15c517c625f86ce8bbf015c1a683e106f115be09a8c4f18fa012c07684c6801312fc5738dfb0b0a15bc004813f0bbd15be25f8ae70baa17f42b785df83f62e7220cc523083107260e487d9073e) (ReplayFast.packedGroup 6 0xc9445180798cca1e0a03bc62f014e01e40e18077037a000c2318559035a100c47387ff151a1d9a201c85707b32ac425d84b70b060da425389ec80ef06f45398077156e24a448441c3814e01e40e1856908c6152429a80030f5e159424184630a19070e0538079037a070c1ec8559035a0dda1ecc1c3014e29cc03c81bd06ea15a42ac8549035a148c2908aa1028a24241ae83a9097612dc20184a7132a0f64058425d8a360a820e1c0a708c601e20dec45f0f9101e6001864104ba1ebc28987650c82097416b80030f5e29cc03c81c3016a0c6c15081bd0cde0b64210881d08aa352c24a848504c9070e320800304ba1ebc0e18513933a2a8c4cf41c38c82097416b800300f202d4229831b054206f40e1866f05b2108435c849484bb000c03c82a1035a06f40e1866f04b90c864c783371a99097653387830a2501e6320876500060c6c1ba82a1035a01e405a830504ba0b5c16c881d0642189c20f83371a91097612e8ab10b05097625b8a670952289412e86ff139901e62298641054206b43b280030eaa01e416b869d140901e605a875506ea0c6c3a483370b06352469f84a900f225ea3aac8a30f5e1d2625b84a90976275c5414641814e1d2432082a08e931d543b28375000622cc15081c311d6031c1c68a3f0e9122ce3aa876506ea000c25782a1028a1d241e1843706b91d260d6831b0a2622cc4c788c915e22532289c4b70a261d223aac76500060c1618288a28cdf1d54337802d11d522ce0fa82808c83070c03b84e50dd612bc32088ea8ecb029c14e85311bb11d262b284b7094e27da053c249014d1286467830b12a10f6e397869d0e59029e0538003070a0f6a053c0a711ee0a74292825f8ad21522053c62f08a62414001831b11ee26cc1c284a1054206b40e180a7150e0e4c282825f06be24bc3a4831b11660c643b2876c84bf0a840d680030636097c2d785c90e93228c19b87490346321a12fc31b0b92228c4bd825f0346077c5f683d7190516be2a585ae860b1ebc3c184a7096a19b41b4891b119a0c144a745598ad21562482c7c908ba23de00181908ecb275c5588764916712ec3d7485794ce1e0a14fc29f1755205647c8ae301ce088a25cc94d128e215c25c47c395b60e3c1e6475b84e237fa141c52f0e460a0a3aac66f147e00e21bbcab109760ddc533836b13d91d4619781fe8e9f05ec65240ab8156248a3a5c69d10dd1d162578a571b0e1412391c3bd0dd5188625783c88b1b31e4236458393461a744d34321923e234c4e486cb10290c660d18c7285af0b5c41f42d991ee24ec5108a6d10710b5e480893f14550b5663d8d0d054e334214fcd47074634f2140c29f05020e641d18d40853f34ec5d1839d1a71063e01a837a8007000c50382d902fe063c16a862b053d063e0018187000615ac0bf82d9140e11943e187010542260c14e87f70a56063c2ab81830b06248c51e81ef05ae0ce2189c62b11650b7e482837485ab061c23242c58ea21d1420f874a85032e941ca8ba88493039447c418f94e6023c1a688ea812b02543bc841d0ea904de54c8b70815f04b463b4003831e000a04ac41b08421d6a049c86f084226da001c2d5054207d40014077811e0ef4484400385aa0a8431082d5012627c400181ad038606f40df88a5125e0a0403b8137015e097c2b582c50672092416f83d51c0a02541898b9b172e2e540648b3486272ecc59e83d7177d097e3a78a670e9904de03b800305aa024c0e1892f05021f646c9845b09162a3a03bc00305aa024c0e181bd037e24bc1408621114a27c419184650ad60b143ec8339049202bc190824d06261c8c0ef807704be28045cb8b9516fe04dc59a425f86322dba03bc93300ee16342f2825f12fa04b463b8c71186a32024becc49187e30d4629425f998e331412f8bf6812b25f44bf813118ee2fac04a8c8092ff305c69180951a6925f6669813118d924be1ba837b069a24a627284af08550a0600188a505020722452c38f1536183e27a83c88503188416a80030a9615ac16283390a7e24a4307839105022292494c2d50b910c864c183208e471d443a784f30e450b7e4bf8a6712f9024e0498a44828b0e3c54d83c88127000c49481ef03ba05140498909095e15ac16a833903120b7c6cd85310c1e2aac1ba892f0dd52aae16a8339000612bc181835d07861724399c98f1b0a1592391c7331bde1c8a54ccccd073a3342006c00d08f52a3e4c78d3294af11ec1e6808f04dd28b66548bf7042a3312307c60f072528065c38b8d17122e4459983d7097e02c218ccb73165e2de45ba8b6d026f084c09b42939a2231fc1538cd480070c8c1498319000527c66d28a86925f0d341bd427f807e00f400341459b3e09fc29e814491f715c419c48f995320a82373c1f5054117262e486e716422e6a459c37111f513266988d290992339a287c199020a38020c7c50f031d0cde19b89988a1f1174503418f8a1e0b64162856b031e23e2310c2d91165063e310818e916707bc150486f9626280a3ddc52f06b91dc627884f714190c6618c8771066e22cc2878993122a21bc40443198ee20b142878319159a239c4978a05061a2a8a18cc50f124a22cc4ea8319102d1dc64cc89d9159a2822373cb0f072a2e5216bc60f091d000e44789650ee2188400182d70f76295a001c99708c60b5c15081ad0006))) (q (q (ReplayFast.packedGroup 6 0x73225dc38f0a3a0f9a25cc53d095d070e1f78ae90386342a25bca090cea264a16dc53d076e100c6e3844e838b14f44c883b7038a18b416d44b1918e0faa257c5690bc10dc62788ac883432b2c0d084cc855b294c1b884ea84df2ba415c84b1085502c6257815704de1c6404f82ac8157367c22e8453004a02ac05889d70972265c56a886a816312dc14c88168157367c22980b10fb2275c05584468973275c40440b19b3e117401284b904a21f640588817036222146bf88808973367c22e80250fb202c440b8375035a06c430d87d6896f223c442888109de1f3a1f1ca8b045621a2058c4bb096e129c05840fb81f6365470a4103861a0f8a005c827016a0c541978d8b117e002c6fe83e909720dcc2248883020512e670c8d9501f512c60f1820c85b30b641f1815f003e0a1220bc41705b1117e3fb8aa5124510de2a580250862292c4c883ef06be0e2421382b3127a14ca1e5c56b1c0610d21acc359079510d64108cde882f14b46858dc90b19028621a844901410dc62188a37149616341b889e88143105c0508922884f1fa40ff44038a7a14b42988b5287df37241f1432186d221c2058c0b106d60c821f6cacb09761b4c44781b110810f8e218858c80b70dcc02d43db884230b21ecca570856102c2d643c580d21a741a243c38a96211a1dec09f05b50eee0d681bb038215e21dbc033051207444b543af80a60dea1d5c0a107dd0ea61de803886ef2a542b0435d89ca0ee41f342df988e30fc61d8c4d1896314c1aa850905bd0d5e1ab874f18c90d5e0b9817718fd0d5606e80d917350806100807081c70efc40540a38b7a0ab41ae80a3121a029c071415d877e05740cf41ab851a06aa1a9c2fb153e16f2190c36713110c4e3ab876106ca1d3207bca7b01ed06ae25881aa808f0a9c023430d9bc61bb2182c5311485040e4138102836f01840db41a7804a173a01ec03d034d005e025801685bf0cfc213415d8c2a057213cc1dd0db1011e11e804681c7038c13c42c195920b0427683ae85bb033418e42d988620b6451742db803e248a115c26b0015039e073822a85b338442c642d78252051a163c199020a00aa162c9f709e621ba0d2c589034a22ba15dc45d159d07ae0ed81eb040d0a8605e8206853f107445d429b9b0a158a149c537140906f60e9800c804b06f46d28024850b14b42578379089d0a0e23d83cd095e0f1212ec095058909266128c0b167a308c6108c3517f107ae2fb82ba8387074c18e41bf838e129c26141bd858e0b740124145819a0752092c3b7025a2cb207bc747115a1d3203bc4b100ed03164d9839281570dac4bd4077818a295a012c98300ee0c4c05580250ad203dc21b8a530c5e0a7427585250776152424e83fc81ef009403b8181004a00d40558003063601dc092862f05420a7449181ad0a6214ac57185bf00d6077427581bd07c60f941d486111b5e0c641ed8c9901ee0a4c235877514ce1dda055c29d00ee14bc55c890b004614c401282a101560a0c1e185bf028a0dd412440ab837e0a141418daf1acd029e066831e804b260c03b8025062501e641a81e4804b009403b80ab03d6029c001831b038601e41af825c80f301dc01280ab03d6029c001831b00f2070e16b82d908be108428584f112e21d9c47f407980f2000c18d8d0703860d5418680ab004a07ac380807900060c6c30883fd05360da4190429b87da0a0636386d48387070c1d4829c838702ac01281eb00f20eec05580030636122c140832080f3000c03c835f038501e600188a30f5e1c0403c8324814f06fc43340258c5e029c1a5829b004a000c18d80ab0e020c1415081ad03ea0ddc22f82d705b2207422a829e804b029c1868003053613ac18d802514fd0a6e1ab8144814f000c18d82db004a0d4c03b80a705be150c3178db8814f0d4c16d80030e020ea4531829b014e06b40fa81c911460f621d4c5310f75029e05583530a861c04001831b09d6294c182828106360cdc1d48d491a7e33bc053845f15de0f441d588068753228c28942db81560d34380835300060c6c1d481bf05b6205422d84650392228c19b8d4a875302ac1a6870107520d4c001831b080612e428982818dce0a02289c31b066e029c22f8dd31a7e0dac4c044b98006228c37381c888070d4c2758037069a1c04001831b0a86294c17783050dce033406182810eb606b41ecc3d908bd0d4e05586210dce0d3438083c300060c6c18282810e650c4e315890a81572a6c055430d811e0d4c48540ab861a02ac03b831301690fb6360856686270fb4539831306f60d4437543ed89ca0fb4485835d895e1c8a186c0ab011e242c1de80b4815702ac03b830d14e60a74298852f1bb20dd41ae862b12110c3631780ab00ee000c1868a7306ea0b7c3fb89d10972359a186c4d511f202d400180ab09da1c04124830d053607240d688a3170a100a26ac0c10186141225cc8351b5e07941fe40c5816a09bc26a80c50e890926298852f06ba2ae448540ab849201dc16d808f1216008c01a840b0a0a02d406083c301550926047890b09720d34380800308b6271c12481c88973023c485834d061b1c0423242b185620c344268906892b1dc471c8a0a88bf26744d088c9175a2532201c4b9096e26744d08bad1191029e4c4898d12922eb4461407780ee366c05341c38f5e1b4c3c141bd8f5e) (ReplayFast.packedGroup 6 0xc54164829309ca0a6c04783c9003a00c413c8379050a18940af429b818e1412149c0c7011e2d8a137c189059200942a5800b005a023c70a826e852332fc67d821718350a2e2b48c8484ff0b4425c41d184fe264c4ca8d8503a22454145899901eb0c1c07a428b929636144ca856b133213cc53381b105c2202437a8a3483a307444cb88a103a20a2c4a5899715160c0c4ca84f705350a2e0e88997132a13dc6c2828b0fea2312145ca71132907460e8894b132a26642798b7b101219544ca85bd035a15fc34e8bbd118907464ca8a67035a06c4404831103a216f213fc02510d509e600e82a084c703b4244425f84fe01d2121c06501120fec72441f1846230620eccb99173e11ac5ae40e3877e038c29686ea83a3139c133826b001a14bc57a41c581aa1e920e1c3f307a215da0dec2f9052106e617c8a78836716c42f984010e4209a20c7c8d30616254a0a6c4d50329052e6da8490827f153c18d82b105d1049641e871f026604bc5a840fb803e063a055c12d191902a61c98391018638ca050c53d04bd024e09f839080b733dc65d8055846202a2008c0930022002c201857b089a116c62780550322250c02d8a410572243c67b4093812600440058465080614f41db844f00a6081c2a184350bee0a1c57b896b0b1212cc2d787f68127002c0088465015614f41db8403089e250c15c8d0b057e2bdc2b78c891b46243c0ec8a3d122207fa008c011001602840f481e303ba0644049846508b6016c67b40939286024c5278a4b0a86088c1e1816f0e71024e24580fb03be2bcc049898e8143002c0f181dd04c60642008c00b03d2078c008846508b633dc0c8805b989e250c02a8c7d014205cc0bc8ca31a1e056c53440118a7a07740f481d303a2002c008852d0a6210cc21888bd056a02ac02d812508d220d4282848c824b10c407d848b15b2369c2e4898f12862bca008c00b00222bdc252844d089e114c1af814a81f7122c12e86731a5d00460a6800b015600442758a7f089900460e9853d03ba078c0f484c5114a00441f78a4b03860c741af81bd0aaa15242298da702ce20d42d4816f0a0a03440d9831901f606e409285930ff106e66298c33000e07c461d40fb969a049407d86d30fe62464400401183a2113c3fb8923154a004402b84d5050a0f220d9c25d0e12062e67a8387182905360e8853d146e062c0a6828b1b2d062e0e889ef0a8616ba0a5c4b501f712dc4b78a23093e20e2055c00b032102a60828c1880ab122c02a8d32814331f45ce82a3039e313c0a580ed154d0156339858b02161b02005c2c91b3e0c44229800b030e12e405080b50366015413583e3031612740548ae303ea088a054c3750a7a03ec18180b50152100c0ff830d035a11b4055838f078a057e37182de815717242c18ab1038902a605a82a3056609e415a80a90b92007c01d833702be32045d08c5319f6329c06c884880ab028429e81b301f60b2405a800b030e12e41888d9f01562b8c0fd81e908060c342e681b9187e314c24e83311af60e241ab84eb00460f3c1c88c4d0486073402a41b98de20ab40dc41cd989a311c1ca8c4881570734050853d036603ec164800b030e0edc1988427015613ac3168dc714c10736050853d036603ec005818705660ad4055c315016a0b246cf818b093a0cc4067841309d60f7c2e48337015632045d0812d18a506ce164856706220b2429e80a11516002c0c384b91b3e10d416480b506460a8c0ee81e3041a127407d81cd061a156437e80690de20d141568a67152621b45d08ca70366036c42440a18016061c0508303062a229416484b91b3e0b0c3ec837508a60c4414f82930dfa31346238c49072a0712149c2c909720a4a156c06909e60d12055c2c909721bdc388874d0e8e0434055429f8316127406783c110e90a4e1e280aa838b261c37e8aa91335028616484b9030e1f641ba843503d20b2425c832303a607740f1820d114a00342e48ae91b921564353898480170b2429e83110ad6367c23283cb0606002c20180a10aae060c0818293016a03ec15f828b038a09ac1f181ff035a08844918a4b06be0ab4565829e855b223c53e89410d3a25120cec063033907161648d9f08ca060c0818311038a109a149cd9f08ca0b2418884e7038a1d42050c00b07960c541818d9f08ca0b2429e8311082e02841358d8b117e13341dd822281430f2c197800b12260282081c0bf089d02861648d9f08ca0b6c0ff400b87960c546cf8465059214f41db83110ad60acc0f481dd03c60ad400585570306033c08180b501420f8c111809f126d028605a8557056a0ab4275848b014214cc1ad841282070b2418a8183019e367c232830306220c8c2628dad09ce040c1e08a3d09060a4c6cf84650a7a0b2421b41038916117c2e4898f19f20d542b2400b9b1614f41e581e303ba0c4418a8d9f08ca0b6408188bf0446002a081c4310205002e1e5831103ba078c29e82d905920edc6cf84650ad637840058db885b3131418a80cf01a2123c6cf82c90a7a0c441918565060611946d682d90e9627da2b3c1e908690f2e16483ca8acb33e467582a5197915666228c3b18620bb45264237921e089a049c86f083a024a0cec19d046e169a28dc4850f65144e2a6886889df1c64111429f9412264c502829f1859133635c8293852615920e6c5290662)) (q (ReplayFast.packedGroup 6 0x44601e8193093a043e668839b19a503e60278ccf199a31b4000834307f6017461b80ed00ca022400982690b6e37e466a8c93199207d4654804b01f20ecc30184cb0336331207cc03d011a184c0278644816730dc076804f199e0d0c1fd8013007a17d42fc865d1b120ecc13485b71bf233546498cc9011a184c322405d98da33340278ccf186e004c5b8803f026e01746bb400198da0004668405d8bf217f46c4858f0166045a000c3cf186e03b40278ccf199a0d0c0328089002600f41e983d117ee332c02b80df154a01740b38c9302e603e406d80dd16e2331c1c4821f19a633146548001033617fa07cc173186e03b4666804f199e03e42d98e1d1bee090c0a8822d08d6335445f841119ae08ec66240f982e630dc009811681df059c19640eb8cba09bc165404f99a2013c08840cf88ce37f2027c0130226332c0278b71195e15d406d805f021e03ac63680f919260214067817719aa10240f240cf87ea023c01e8e49045a033c2058cd7050a3312075c3f5021e03ac00981131996013c5b88caf0b0a16c42ba80db00be00f41348cd5093a093c1228c93045a02140b98e4881d730dc07580ed0415013e0778bf7021e00f40278d7881df30dc077810f01f231b408e8cd5186e03b40898ccb00263344088839507ea09a42dd85fd0c31044e0878c370026177c5fb838f199a334404880d702d2324c1c48b71026e097c2c280f918da06cc08e8cd481f303e470c410f99a6044c66840ef992605a404840bb807a04d405d40d38b4a01d204ac0d3163d02460488cc701de2dc404a8013021e0714178410f8a3a04da048c1ef012203be61b80ef01da31b404a803d026a02fa048c09116e2004c12b4091812228b2077ccd101de334c087811383a20e6c088c38f1999043e0778cd3012a334406b8c37008a004c66783d3012e16542cd850309c204440878b7102260e6c22a8ccd085207ec0078cc70a12335a089c095002630dc0228cd119a6333c1e9810f16e2014c21d8b0d0b3a3332087c3a705bd03be66880d7186e011400980ef16e2043c667859f1509043e077838f022503be1c4809599a230dc02280910026332c2b9860516e21654281810f072a0e846668cd301de0e3c08883e9087608240a18094821f334466586050b2a140c009857316e230dc02282e919a605d421d80ef021e0484666820902861192090c6050b2a17b4721859107ae020c032833d02420dbc24081af14cd03be61b80ed01de0b6a0bac6050b2a140c06b804502ea005408842e98c0a165428180d7087a179c00a817481a304d406885d4841314741044213874e0742104c2131996124c668820916e2050c05441c3995e39e40e142139996334424982e905da06046658cd119a60e8461b843d071e333c1e8821312f10bb66658cd119a60e8461b843d00261d1a174c20916e10b7e2f180d30f950a6e1d081d084c30e940e84209802632bc2c784e103860822117c39b03a1084e13083e884130e3c6674197872e0742068c0250016049a05dc7ed040d004e668801302562b8c089801302562b8c5b8851d199601261d181d080270124665801318da04ac01e80bf01762dc2009c0491996004c0688113826e0742068c12b007a02fa009cc3717ee04ac6e48c9302d238540758049199618341c78cd50026333a064c3cf06e901265fb80d7025600f41eb8049072a0e8c6668b7103ea081c0fd8ca90046331c10b866315b6166466b85e5046a38a2024cbf707ae01241af80c904120344089808f199e0fa419f836d004a199c0858c3682272dc41eb80490256065c08985cb0b0e124c72d860502ce0d1a068c0c916e22fdc26f80d0841303245b88cc717ee0c341eb8595038a1572064cbf70412008c02880c91951082e70c8c6c81930f5c02480d7025607ec66386630b2a166c2f684e10bae335c56d8ccd07ea03243f5842519a610ec2498464841304ac01e8206832f0fe41fb8cd7120633520bac3d708fd03462c78560817704b461b403d85d2082405e80c30176030434b8cc701ca2dc4041805f09060b7c66880d1079e0f4c1eb8ccf19960d346b4829b098a324c01e8cd707f208d428481970bc6161427d850109fa05d46ce419781ca2dc40cb8cd3026630da01ec3cf017633441e98ccf07ae332c1a6829b192635a426280bd0186030434b8cc701ca2dc426b8cc5045e084c176820b134a00f2176cac305ce0bb466483311b51065e05d80c303c902ee06180bb0726333205dc0c10186335445f8bf70176333c0cb80c1018622fc5fb820981d2331c0e280c1018622fc5fb80e516e20b7c1bb855c817733440748cc70182030c45f8bf701ca2dc416f81c50c0202ec2ca41c5842633120cbc0e9198e03945b8808300ca33441fb82df01a2030c1e783d7199633141a6822f078e13140cb85db108617742ba8d9115a6178c0bb8c6d025637246494197842608bc032820914ea065c6548911061a07140bb817b192603e4636430d8aea1582174c0e117ed0b7e16f80c305d235ac66542e999a20e8c0728b7085bf039409b42db9926187c63641a189520682038c3bf00e108ae54580b50455091e0ad858084031b14123820085b3157c24c42a183022b8a14fc0b50496003214dc4791b850a4e224837a850b021c347426f88ce122a0afc0250a960624005831104de061c01281891bca) (ReplayFast.packedGroup 6 0x56610084e9046e02240418087013e307427884d30dd1003604e80850106021c5f7820b040600340d7409f8d3e0c1c343400d813a0034011809f09ce020c04386cf0452089c3e18763180a075c25f8bf4813f022404180871802139c1e08d71044d0036273815900ee089c4fc800c813b0214043819f013a07140de86a2813b05bc0cf8209013a027c05286c90102086c17f84e70a5e0a3c1ec82fc8437022451c86af0cb61ad2104c08501121b9423986da833f05bc0528209033e1adc0e8841b0435067e0528085010e067c1058c97010a021c20f8a490d09086e0428087192d082e04280870d060bdc0128660833f091c04480871472067a104c089010e1b94104824709a21b82104c6a30407021404381bc83d702140438a48838b02140438a5b0d42292434541c394721b5a0d7c1a1010a021c0ad81ae837b292449641b38112021c37084d10dc906be51c86a514921a620d0c089010e18720cfc4d10d6905de041808702ee24847074177804a067a0b6c177030e05dc00181a1036a05b426e8a5e82db06d40b681170006118c229856d037a21a40d981ae837b02140418a3b0c6506d66f18e0e8367086c529806508ea18c20d7c085010628ec31e41a182ee045c231845d000602140418669034218a20b6c117000611742318085010605b43348629030e0686585863e82db045c001846302da06840c386348343020c043837d0d99067e10d806a82db02140418a3b02da0426084871682ef1b240bb819b94b61b0a0bbc0250436153452f417589ce170c0cf4111822222220b9c38903bd01462a7805102a505ae04783a881cf2b8c073820680a7114402988c082cb11dc226416194fa1cd208bc2e1022d05460318dea808b1bcc022879902161e2208bc161022d04de33681d0822f045c0128890822f058408b813702a207444ec8a0906d2129c377829913f62af44178513137d05460a8856b09fd05460a88161141105460b081171b3e05440b282990fcd05962b585490a3e21a42b585490a4611341ba416182c204dc279865482c315ac09b84f30a9214d437a856b067103d607a87f682a3045c55a414587220e4c01b8144826f04846cf8117156a23a2091c29914510486012888c822f045c2b585490a46048422689d4824315ac2a48525053a045c446810d02161ee40bf876e822f15ac08b85490a4a0a74291844d0ad621ec4ec89d30d3a0c0c51a8b49102d045e0908117030e15ac2a48525053a048c08481890e2d048e3c686650f25048608b8187087615ac2a48525053a042c0c486f8822f15ac2a48525053a045c4448891023b0f6c0e84117821a042c0e8811702fe1ed41ed87bc822f1dac1ed877282272144086879e8223094c496410f80b2069a07fc10b088903e6012888081eb00cc01689ef01f503ce29e82d1002215442a440f185a2009400840ef8e1213a407880ef01d6297a077c56909b60c0c07783270e8103c63848a8b0ad2136c077873712321d02077c5370e6a03d439d40eb8a9608aa06ac34f0525034e07f81bc80a301440f540d18082393205dc2c9146902ce5638367094a0b0204dcc4d0a8e318a04bc45313ad02461ff878a80eb1cc40b540678e2a15fc3924065960e01761b281d0809f13c40d0404d804a2152022c109020e212a01ec2ab1741003e007803d12b1003e19189e113c60094007887c807b279c2b589e305c21f12009c4ad09ee133a007c9e712b214640d681b11036004c46c87e1124e0a1c1a9800e802714640da81af036206b436984a70d7a1afc29d8067156a0d0407884cb0bb6004c55689268027095440d82e7100633744f283530b7a14bc1288b810665003e53789e4800333440278ccf0002332c0078b71002632bc0e185850b0e124c27180eb0596121466a40018a3a0002007c001007a013c6678cd1001e07d40fd8cd71952331c06e85090b6a331201ecc37199601340278ccf067e33441e8803d19a610f41d0836d0bde059400980450e8e25e409a83e918da03b407785e6808b114401ec04f186e004c01e814307122b8c5fb83d507d20094048871302ce05a40868c930ea60eb40814001999a013c6678c37002633440008d770bfa163c0228b71007e2712022c04502ce02445fb800105420172000c001017604da02ec04502ce02445fb808b19a20004561806501b60172032c04f199e33346bb85fd0b1e01140b3809117ee022c0008c3700262b0c46f805d81a22dc2022c001199a013c6678c37002633440228d7d16e204dc01f80db01a501160008493017633440278ccf199a0fec5b88137009e333c61b8013007e036c0e180751996163c2708425079e0f4c06f8bf6800301740008c3718da03b40278ccf199a0d0c1fd8065011202cc6bb80f90b66197472d86530766119c04b8cd508d6324c06a816702de2fdc022809b098e080c66240d582c2007c6bd810e812f33340278ccf06860fec636800101660e2c07c85b30cba0ecc25684c50ca6119c2dc81231cb637dc6bb8113198a025c08880d5199203cc64981611bc2007c01a890c81e70c8c276830f0a76130a06ac4111611025e0b38097192603cc0c38aba812f059c61b808d02de240c5fb8cc7008a035404b40f3998a30dc076801301e61a341738da91991044e666804f199e0d0c1fd8c6d000202cc1c580f90b6619741d984f719ad)))) (q (q (q (ReplayFast.packedGroup 6 0x2a5c50940ad969220da052c04f0ad6009444389f50d3a2d2418180bb1049013e4ae80ad004a224c01280ad112e013c2798894809f02b444a8537037e02b4027884f112e0b4434e853d015a0c0c183860b10b1028e3e8888f0d962162027c025015a225c02787fd0fa1013e01280ad112e0c2c29c80e7004a02b40278859112e083c29c84c5175a09ea027c2a30646013c05180a50a5e0ccc2768844814b139c17d8af5014e093414140a3804a02b444b8d8d111d013e052828d051e002c0568025112e0c2c29c82a30646028c027888f02d605d2052c00b014a02b4012889705460c8c027888f15ea099c0a040a3804a070405180e794ba223a056c6ad13f602b447189f501ce0ca412c8d0303a205440d984b50a2e276c57589f28367002c1af836706d226ac58e881882a313cc369836902a1039e5da835f0da60142056c9f5119602b4191800b104a323c0d981b7035a039a0dbca7d1256153c0d980ad0646323c07840e785a203c42a7855302a60ef407341b38d5a238a056c0ad106215a4419883703a213cc005869d15920c1c408801b0fe102b605689f5022215a41e181d10ad22b3c50f845d159a277a088c1d10ad20f0c05a8acf08ba044450d8acd13b504460e884f3159206dc6b289c1159a26aa056c56900160c8c08881b31aca006c25e831b015906ce2b483c303a21ab447a88d106e223ca088c5690786285c4778d8d1431026656481d0812f0d9c0e84075883a0742005c1b3012e002c03a8d03022223d42b4849f03a223c428880990fbd06ce04b800b00ea340c08888f50ad209643ef88ef03a223c433680998fc2234426d88a8801702643ba800b01321cf40d986ad0e5106ce03a827f01321d7c37d80250e2e2b140d7c36903a102660e887b300ea02640f588631566238a04cc1eb00ea11740f6812b0016151c4d981af16820e246bd8099039906be0378a9d1ad62d3203ac075035e24e4005891912d906be005895d0242002c03a892d123225a203ac0750223002c356895c80eb06bc088800b004a213c45c88f5093e0c9c19487df0606094417d82fd04e6052403a8294835f04443ce800b0d5a1e9a088c5a3012f2574005c025110e044417181d1022e114c0d7800b0222025c18881d703661efc3f2892c83670744210811708a6126a0d7c7c113be19c450c415f88ca045a088c09703a207ac005811708a60c441668769091606bc08886470366057a088c025020e19d408841af89161b74437815f95f603c2005c1eb012e045c229845d1a060744100815f016a009416681ed14d6314c0058265035e19c43234201804a1c5c3ba875f0ce21bea0f6c10702161eaa0f5c025110d025e04b89f483af0b8c4e7409783ae0b8c4e781d1012e045a0ebc025110e238c3d98ab30ed107161cc81d0837b13dc0de41c3944e13c451441bd89e628aa0dcc025001506de1688afc80d7153c03541b5871e13d421540858d5602141088c068367146c3da415d82f60572028ca05036a01444ea81b30ede340c4ff8089811207420d9c1b505a201444ea8025111a115c4ff80a1012e0742028c1b500a2283468189ff0366258c090c1d108420c9c16c850a80a306d429e81b3004a048436882d1097200442a9852b00a2054c5718228836b06cc4b186ad11d10486090882b119628120d9ca05004a22340d988cb105506ce0d98a0d13fe045c22987dd092e26ec28989f68367009408b84630ede11744ea888d02160a5c012888d04ea09dc47483111261047e169811e835f277427889de82a32b04007400d801a0542068c00d01a1068600681b6802f003400b419f801a39320cdc00d1bd105de006851482db0034678415d801a29da0acc00d1c91055e00684ca81c7003412d40b186e622f204fc36306ce0c8204ecb1b1129022622a89d6810f117408b40858d560e1c10a8cb0810719ac39a408186060af2038c38303a10036518816d001a18ec0388633148e1932038c0810d9217c40384081833628c40428071001a0224041808102ba18f4519864c810b01c4273800d036a05b4042806b0d45021603884e7001a06d4042815d00d61ac436f808901060f741af836b1496003a042c07109ce00340da81eb00d624b2040c00d02da02140438639149218ea038c00d00e217a4518864a80e31acc006c16d02ee01c4006809d010219e43678bad0db5020652d86c880e301c4168828705fe020c043816f17f50036038800d08d2027c1688080813f01c4006846901c6027404f86570dca1ff433e409f813e194451c865e813f020c04382190d5a1a0204ec00d00e211a4351809d0d42038c34d8a390d49027652d86a281030a1c0428089010620b40ad8317193e2fc41e088be80e31a1c04f8085010e0bd2006c09d010201c404e800d0106021c6d4809f17f9003604e85cd0106021c52a8071001a02c4487831b03721b140a0853d06b102c6041809d010e30140ac800d091501c604e80850106021c5f78071013a02c4362842f033e1682058c02902ae01c403d898b0756219a038c0710161067e041808705a62fea0accc030abe2ff2058c09d0103020c0448087180101c6006809d00e202040d981c30341020604081ed01621732038c08105de09b40a0400d813a02140418087001a056c5f7400d804a0034038800d033e02740ac419f810a021c34a82f7111d) (ReplayFast.packedGroup 6 0x21c0018323001e04343d440bb989a31443088012815b06bc36940938a6e0142044c18702fe000c0af4087804a000c0438227111221ec044888a810f000c08b822908c9004e5a082111891000e17081170126004c23080870a3a000c57180ad0d12032c1f283e11512058c08080d502a102b60018093002615ac0758d6501bd000e08b80930a3a004c23080870ad6000c16180eb1aca1fdc6c5838902fa188c0a88df301a9000e001882f000602b408b84610e12045c0498461010e20a41af80bb0da620ea05dc201024e05ca056c0030026045c2308087064606843848111020e1ea408e87868007024c1af8013022e000c23080bb0a7a0c441db8dc7034202b40b487170e6a19ac3b640ad8306047c05687168343045c049851d08c231345358c490372084413c8b4083071f1c3cb866b0f4505a608b80130006021c22983230222060c0b482010f5105a608b801308c2114c57c809b197206e408381b10c91044608b80930026000c23080871112080457c8173037237240b486368177044400180130176224450487ad0532041c3d040bb822e04440018013010e114c0c180bb0f21060e0c18107189a0a6410089fc830722240a4c2010935047e08388908223045c230809306be000c38b8b150ed902b658a877e8127045c23080930026021c48940938126045a009c56b022e151c0568557002611840438183022209e4571810303f607d40f48207015206e42198db1034e083456f814915b2171410e8223010e09bc08b854706460214000811f048e068c11f81a518ee348467981a11a49069625f80508347347469882191a4d047e20983d509da11c44094111822e004c049c54701260272071c611013902b60098529089d004e08b84610026297c2a38183017e054a009c1170a7e151c2a9862b08920d7c0018461030606e405f812701c61c5c00981a904d6078c19781110eda06c4056411188de1cac533872c8027045c23085530c5606e429f85470892000c2b58013038208841618d65146a25dc0b882f90349038e08b84610a8e15ac2a9862b0372049c0c180bf010e147429f84490006099412f81df0222099c59a8b41172e035c1fa80e3023e004c0dd82c3146a034c0d240e381da045c29f8547035a06a419781e3034600040bc823d054e038a0d4c56b035223ea133c117089215ac0a98557022205c2132cb4f04ca31d40248c7a84cb2d3c12fc51d015e077a12dc15b0601095e28e8d0700923432121cb931a1e082c1308d090a3a341a119c8e5175a280a115c4850ed507de6ab8d5d04162f020ecc23301ba090a0e2cb9d1a32071469141cd839213940e6852d085504b6108804918be183462d411f96ca31ac0968c32815f08440578c4882230f942ef805702de07341bc826f06960352087c1110092076206ac21f00ef07641088d25193a11ac68f405980ee0164012855509d217040fb407783ba047c02c82d302a614f406a852d0a5e01dc0d240d585a6077408f815301aa08ac02c80250a7a043c2e98a571c0a214a115c1dd023e06ec48883ea81ab03540ee811f0512244429e82d302a614c4115810e81ab077408f805905a6054c681853d0a66162430b82a901aa170417185fb0e320c144d7867e82d3305465081691899095612a8b370426307a12ac22f04162cea0d4c1a903fd094e3d781b31a8a35241178d4a84a3345c5cd81c51a41091e20587b0848b056c17f41c38386128a10fc21f1a5108de0ad81d6845713a41f54189831208a207bc0f7062508a608b845305c201a41148c47013608640248c4901522d02114c2e100d2045c229851d1892026c1088389168101a60c38025010e0624170856d055a01a433b8187004a021c0c483c4844f118c08b421f9a5e11ac650421b834e11320a8c1a702a107461c081d084330e540e8421588460742108c39d03a1082e1cf81d084130d840e8420388b20742100c42103a107b622a81d083d7119c21c400b88da002a0ebc41500150736203800a83930efc00541c3890e002a0adc15b001506fe2a6800a823f14f408f41bd8b2e2b6a0dbc41b03a106ce0de81c2834f10c400541758a9e0a1c299416b8a52100a0a8c3fd00150506175800a8223346c68a846b193503be0e481d081cf0dd402c80fb09d212c205dc7b70f361eb43c240b381de1c32056c6d30e15028e4b381d10146257c21080a5985a0142051c569004a217c051895112c202b468188b700a21eb405284db0ff502b62b481d1004a217c051895112c21cec05687fb03621eb422188b70576255a056c0510ad207444b080ad159e11743328956815b15a426d8051014b0ac434e40a392c2009442f81d106ce2b2c4b2885d0166139c3fd404f8042008c25940139602069a005c04f001627cc00981d10836014461689fa8017061c00540138016061c009409d8b920742009c00b0026045c0bf8464802715ac00580130b8a26d2009c00b05c626d46d68183014a21a44fa809d1272287c50e8013106d0276001809d014602b457f88f11066286c49a82750d7502b64fb8a6703622092052c529146e122c05a820706560b141a440a3813a028c427409d809e0c4401280a5142a225449a80ad013a29f2056c04f014a287450a811708a60744088867514210296027811708a615ac01281d10016029450c8897015a03ac6b281871386)) (q (ReplayFast.packedGroup 6 0x3141c8803505ad069e70681a6835706b40d58213045e2e920d6cba91a82082c6a341ab975608446a141a781de07d40f481a70356043406041a781de07f400581e9016a0384004822f1a25038605a8219053601c46ad40cf8ad237cc0e140c1831a03046a18d47043234f2060c0c11a82065c69d40c1853608bc69c403383ee00cc5dd822f178500ce10982111ab100be0728037018606b41c680ef00420de407084d5005e15541f580c3006e00cc0108a57019e086a017c0e5006e030c0d6838d01de00841bc80e901c200cc01784ef036a03040c5cb3f0a4d030601280e5159e04dc26a80ef06be030406582e50a9214942908a8103162b3c0d341b581c203a4019802f006e030c1c680e501de00841bc8acf09de04dc26a835f030a17140128acf0b5e069e1f681a6835b039406180371c1a0e340774173806e05cc7068021030a060410380ee82e715a40b941a9907e35944e541738c0e128a0afc15f035e05ca048c40d071a35ac5704003800602420d3c00304a5068600182dc833b000c6e6419b800629a20a6c0030299063e001818e832b000c250419380061cfa062c003018904fe001813e8323000c2d040a78006029a0c6c0030561062e0018af48313000c1ff4187800629420c1c003136505fe0018d7282fb000c1c2417380061eba0b4c0030f0501b6001806c82c7000c3c0415f80060c920a8c003191d052e00185d48293000c2bd41458006196209bc0030cf504ce00188348263000c67141218006368a08fc0031b01028e00180a28233000c4ab411780062552088c00306390436001831a820b000c4b940fd800625ba078c003063d0366001818c816f000c3a1409b8006219204ac00310c1022e0018804810f002c0fe800b0a8e000c0458c43168e036400582d105ca318c0938c2f0262079c61c8087055e029c62a408b83f2002a043c09b04c2082c62c8d6b18b901e6043879880bf000c03c40599a8e34146708c63177e02dc648404380060652020c13316ad00e600187030c9d00ae001831b014e052a013c0870f1d00663b98aff00a1002e57c802501e200ac2308027012a002c01c82510a860dd47068dc70bd60162005c027003203f467a805f00820004118802701e200ac230800b0e360e4c3088d1707e234bc021819f005603c40bd808a812b009c0fa80fd012a009c078802b08c22be401285430a7e0e4c04e8375152238343548dc709b6382207ec1ef004d025600183f119ea02540538d0c812b017c02080010462018c01580f1001602540ac80470115025601580f102f2022e09c8c7a80bf00ac078814306a901060ee8027800603c40158461004e071c01c81ff00822a6c1c9851d1a620334061805e8083000c01381c7007200ac65c8b9b008207fc078846308c2027407480950325017e68b827100e2139c0da40398056050c0784027800207a465c80f1005611840058b9b00be14fc0f18cf506aa245c2c2858709c6396c0138d21013a03ec1ba8e0d079e198c60a808b00ae177c1f280391a520cec1a883fb07660a7c264402795f22a6c1c78145056a34c469481d3004e0acc11a897518f605e4686402b805603ac07e810d1a62147468b810500e104362078504820b0e3c30740fd819a0e4a038c1b3035e0a02015cd2d01e2348410581971736345c0fd8cf5005607a40fa85df000232e469480fd00e234341268d3119ce132425f8be881fb000c696820b173603c407e82a3026a0c7c16a40fd9a5a082c5cd81fb19ea000407881f10ba23624005813518f604646264071868604d463d8017189900ae696820b173607ec27c8c1519ea03c40fa8cb9031607a400082310332143c0828c19005601c469880b5098a03f41268ce71a1a067418482a481fb000c1518505014e04d416a40f181e234b407e8d210416065c5cd8d1715c602fc0fd8c1503d207d426a8cf5000232e41638d3081fb03f40548b9a81fb03c469682610a3a345a078c00b004a313407e86f9001603f40868d1701ee03c404e81f5022103c61c7861101e20fa2088ccb902ce2b8c0f481fb182a000467a8231020a15f43568c18821b03f46268389173600fc04ac3891736059c57c800b0a860dd41e78101012a3052080c3e50aad03c60b780f081fb1174229800b09361daa01dcd6501ed002e01d800b03bd03c610f81d6801700ec5cd8af90256372470a8127189a00b407e81331a5a002c22e80f0801700ec0958465093a002c10f838f01f6094201dc03b054604ac3878ae303d207ec65c8c150002015467a403b81ca04ac08081270e1e2b8c10380bf18f632e462680230076345c030812f01da34b424e8d2f02f604341c88d20821b0cf420081e903f6000467a84f9033208c40cd410783d20002080c003025615ea075c51d0895032e0018190810f274c01280868113000c4ab86ad11ba04dc4664087810e0b4403440878006255c043800f10f615a40348d030eba041c4658919102e249426d8c4d135201d44ec40878006255c09089d880d3000c4ab86ad11ad000e001818900d2003c08b84530292000c4ec80698112021c03480cb020228240d78acb0586283a034c06904020292034c1890006003c034811708a603aa080ca09053220ba075c447035e27f206fc51d188e012462640d5996a2d940248cb88197000c04387bd021a2762034c0690112) (ReplayFast.packedGroup 6 0x5c01180450006013c000803d002e00242318046809f2b8c01281db03c2021411186f0808f007c684403d868a12fc42280a28047000c0048463002e311400fc13701b1000e012800908ba005c2318003184e007c5a080df004a0024231845d002e000c613801f0043004c005401f95c6001c0fa81fb03d230cc61f86930001000e022830b0312000c0848118802f002422e8569004a005c09f801f0a3a38341ba8d651b8e04040058abf0046008401e81e303aa092c042804702c500f601285690012118c0058017003e147409f845d1c1a0dd46b28dc7157e008c010818503fe04c4023806d02d202bc01e4047804a15a400484630016005c00f851d027e117470683751aca371c55f80230042006c2838193036602bc5d04023814e053c2b840219a1208445c9401f803e002400b845d08c60084011838f07260fa4053831900a5008e00b809c8043002429f8017027e00940b7809d07220e4c2cb80a705f9007e004800b093a005c00f816f013a0e3c08781d6803f005c04e838f07d20f540ca40178012118c0548ae304f211742b48025002e012c023854f00d635ec387800b0042007c0118adf00b6056c053814f01a607ac11180850a7e14cc027850709b20f543e687db101a36f4382404b8712002200bc0090712002423180a915c6059c24e870f030a002c00b800d843231dc6088d2502f2035c30283f703d216440068000802f01bc004846318ea311c65a804b00a207440f480170001011e0fd800b021a00242318ae3008e2c741f4870f071e02140b1805b9a0e086468440478012118c02d870f008d016e086800908ba118c036805381ee341a023c00908c62b8c13c8d7b003e008c277800b021a00242318ae308ba00940238d07181a31144de83d70f9a042c40640478012118c571808502c500de25386d306be13041bf80ee806b349c0388d128053113408c400f9b422962004c009019a003c56780a10aaa00d401480370016014c02382130976348a014c009019a003c050803500520dd401bc00b006e0a6c1098b94806f34640248b9c806b14f40f4814b0181003e004803706be00d405a835d001e002a01ac037001200d40c380a70052002c14d800f00b60e3c1dc80e0801f00a401a8037001e0a6c00480a700c6063c687400f80ba06dc0074063835e022202dc35f07ce01ec272815f00e2352a01bc009014e00dc02d800b045e344c207840d14c9016e0148035006e002409980a700b6002c062822f0426167403e804680b7002406680291c1a07540008035006e002c0048029026608bc109804703ea052c03e83af0b3a0cec63b8c49002e32da023c51d172d00de68c8009014e343c06680291c1a0754000823d00c603ec01a813302560fc40948c7d0e3a05e402388e502b2085400540358012029c01480c3019a15a42a4851f006a060c093817303aa00dc02d8d1906ea02fc6b2817f1a01016e00485690186002c251822f04261034025cd13017e2e5a01bc037001203340148035030605cc0ea8001024e15a42a48525014e0fc46878c7d0e3a057c11e8179060205bc6278c1702762e740fd81f500b500d600480a7005200940c08035028e012c0fa81e9000200dc6878c4f18fa32ec38e801700f2082408940378536002a01ac181026a04a401a80f5006e0712025c18102560024053814703ea07a4000804b18ea32d468381990171012e2b485490a4a0024053802901f6147400580cf018a0c040c64029809600a4050844d0016014c0f4814b0831014e1178211173900a6004855b005211340a38523095e04ca014c009014e03ac063805300520634062800a809702f4025800b04260a6c075800907e2030c6898b97017e07ec0f4812b026a31242268cf30002106463b80ed01ba08c4053816d02f2342205ec04b0016084c07580090546029c2ad8c77172e07a46ed404b81d6348a01bc181023e16ac07a8037172e09846894037832e082c5ca4009817a04ac00580e7026a07ec0fa81e9006e33dc62780dd072631f400580091a4617641fa8d0f0e3a08e467440378016039c0f4800100c607d405e813500fa03a414d822f01e215a414583930a46344c63b8c49196e16fc07a80ed0096066401b83af06ea231c19d83cf1a3e055c25183f30c0622c41d840f1845e039c0f4800103f602f409a812b0726123c63b8c4919e6349407680dd04620fdc0ae40e9817a00945678d030aaa002c073814b03f607d40f482b90832342c18185d9089a11ec1128327023203a414d81ed07da03f2074c3351132022a073c0e7173a01241088d191ad6348a073c29b042608bc5ca8d6b172d030615f82b9050e044201bc037071a069a05ec39301e20304247819d019600940218191029202f401780ef006603cc0ea80fb024e07fc0e781ad122208ac11b40c1872615a40508549024e14940738185094622c4015825b018202fc0d581cf00d9039e1c980f10142069c0be81d5004a036445f80e901ca07fc07780e71b8d03c60c5802501e2054407940f181e2066c1c981b501ca05920dac19b02ca02fc2284165831a06aa078c0250a9e03c40a281650022049c0da81b9826e010a0dac145001600a44f7825d0292073a0b2c527095e22c4292824481e3032c0be8527014212bc0b280f10a4a0c020d6c10d039e01b412140c59a1208bc68740358142))) (q (q (ReplayFast.packedGroup 6 0x1354011803d00260f4c005400d800200540758033000e08aa004c00700860024293800709060062004c02d006a007c00a844d0a62086c003800512b6000407584ab002e003c00882ff02de128c01589b111621044092800b007a004c01880210012003448e8b03045e14240aa8b668063084c1088030802700544538012807b021c02c812f008100d600380d8805b0014016818d002a024c591821a805b06340164031815604b2016c10d005a028c35688e4805b117400f84a3012200b2014c005005213cc476402980520094279889080531ab4018827d002a10b4014803109e606bc01e8203006900f6223810b006b001c05b403189e62822016c0010355008e24289b680432d2c5ad812f178900060fe8000803f1514000401d8a82000200bc1f3000100562a3800080272e2c5b48ba716ee2ce43498b54802307e4000400f83ce0002006cb59171e2f140bc8176801709541244009801208bc5b38217171100265c7821716d5001e1728000800b0b44000400389b61f8a000c0110002000c0028007101e009414c8872800f001400089b8800b0024001800f08a6017422340038006001400080090972003c2318025000e002c085800908a6009421f888a8017003c00580030012001425c8001004a118c003800d0012118c229843f0efd003603a80a480170094004800508c6000c25c800f0002001c3ca800b0da61d62005c0250012001423180030972003c0008007021621dc43c8093002d001e07b81af00ba1822000c0050ad200042d780b480030094004800508c6000c25c800f0016001c0008b4101be0082003c6fd015a0d12000c0250012001423180030972004457181fb03ea07a400080070de20ab4148400b800600140048463001607a4025800d003a0ae46858af7003e004c00a401d8012118c5718dc902e1005600180050972002423180a9006a07a400081a50345004e00285690b5d002e002800f0ad2004c0d785af016a06cc5d080490015004e00181530022003c004800508c615a42298015003a008c58b802d00a213cc018803d0026314c0858ced0e6a08143be403d800a000c0048463016a007c0e481cd0dd637245744031850e0912016c01b053206c40858160804701443698828803b0054002809300a2005e001800908c614f401284f30da6025459485630102216a00ac0050022003c0128015113a1b4c44f4015879e00242318569004a00540d480b30036042c3ea40158012118c2b480170216005409140178efe006c04140158d222822009c4e503920f32008c00f000a17c405a8011035e125400184b90ad22bf468e8d6506e900460028569000617c405a800f097206cc57e8d6506ea347402e89b8801f003c0028569000612e42f880b505022bf46b283751a3a00444f580991359004604b89a8801f001400184b913b2000c25c81190012118c29e849f1232207c3f780810d3900360b58002800f000c1518c3f000e0154619400580060a8c004800d0256118400880170016084406d80050a3a0dd463b83cf003a349c00780b51a4a004c26283f702f601cc0cf8585045a16c42718505022a102c00a83b31a3d0076006801100de005c002851d003a120c011803f0175008e00680110006002400b80050a3a0074137800b07f211841ba83cf042231dc06d804902560a8c039847d0b0a3274271824f1a3e0ed42628acb0365007600583f9042231dc06d812b1a4a05ec009819f04763392009c00b00de00fc00940058016036c024800300de0014095853d013a31d41c98a9b056a18441f88d1d050e346c0d0817b059e341c0ee824101a2035200bc00902720032008c009001a118400e826f1b4218440df8023081200445cb80e317320dd41e7865300fe166c09c8009000611841ba83cf0a8614f4060810103ba078c59a8b650cc62e0a008c01d001a0024001853d027a004400b812080230024006813d0022000a011c1e500110076004800d003a008c5cf813900122a6c0018b97080202d4262846102560a8c5a7817b023601442d98e1d03a219740168e051732027406483b2805b000c5c982cf03a6078c2828b830016102c0ec8b988047000c29e800d001204f40f48d0b08320ae40ba801f8342176200ec01d03ea00740068b9f174207bc5c1801f0272002200ec009001a00740f18139000614f46858419057205d46f2401d80060024006812b054600745d08cfb1a6e32fc09e8c8118a6098c2dc8dd503e2041a00ec003003a2e7c0ff8b83003e0adc2af8b92803f00340958b4f02f6018411a840500060a8c08d8e1d06aa056200ec00d0286002200bc28703d20afa008c1e9059d00360048465003e002c001853d004a0edc0068011002e023400e802d0062023c13c8add00ed007e294815301ca040a00bc00908ca000c01281bf02820234008400d800600941378b61037e0042001c009000604e40938003800600340288017003e2824100800a803f02b402840178466028a006c06900060024230800d00a21c9c0518017175a1de200bc11d0ee500360048461000606e4005800908c204cc1c980cb02ce017c057814d002e2b8c1c4805b001a299200bcaf30632157c5d0400380060024231801701520e4c05382571725005e004846308ba009400b8023000600f437c800908c6005c00f8318807b0024231845d004a) (ReplayFast.packedGroup 4 0x45a008c029108900360088003801a000c009400d8012000c00a8001001e0bcc00f8005000e002c033876103621b4c01d87068007000c00b800902320014044800c802f003c220800a8007005400080370052007c0518b7b000a1f8442280031155003e005800f0406004400782030027001400380ad03261a72008c005000e0064397400f8012007c0028119001e27ac47087ad10460f0c1408844801f002408c8001002a001401b800d975a236a005c00d0012002c0038717040621fc44286d3053630b2006c009001603e400382030e2d002e00a80a3001600140088039021a33f4007800d0fa6096444f400d8016001401c800c801f002c0028039001e00540868cd9002e33040cc801119fa08c40008bab05e6007410786430b8e37ec0e580291a9606f40d5400b800a028c0058851113a2eb444d400b800a006c010800b0025006e004801f035e027c00d80268043002400b800f00220004051801f002a00841ba801b087e009a010ccff1766336c66182590462066432185c71bf61b4c0e540198d5a02da009c89f001b00a46d9400b809a0c2c04d4009801205140164009802a086c228844d0012030c01788c10162002c458850c8017005410d80c3089a10cc3d8845100ae03ac003800512b6005c0078011000222d4019800d026e)) (q (ReplayFast.packedGroup 2 0x1c0058001035e002407f872c80131ab4051400380122372000c009000a002c00a801f0002003c1798003001a240447084a7035e2af434888d51aca1f9a006c003002a000400782f3003e002c0068011020a1eb46b2808a801b0024005800d0006003c00989eb00ca272a009c0090006129c0088119157a) (ReplayFast.packedGroup 1 0x4a001c00080a3000a1ab40014007800a001c005800100121dec6de88fc8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27071 : (runProg 6 (evenMask 217) (s27071,get4 s27071 0) p27071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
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
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s27071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5242 u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,(R (R Z5798 u43 43) u107 107),Z1027,Z1027⟩,⟨(R u7 Z1995 7),(R Z6976 u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3663⟩,⟨⟨Z194,(R Z5377 u115 115),Z194,Z194⟩,⟨(R u121 Z1268 121),Z6192,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2346 u110 110),(R Z7256 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z4359 u120 120)⟩,⟨⟨(R u65 Z431 65),(R (R Z5496 u114 114) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u85 85),Z6576,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z7713 u104 104),(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,(R Z4748 u120 120)⟩,⟨⟨(R u80 Z797 80),(R Z5659 u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1768,(R Z6822 u85 85),Z1768,Z1768⟩,Z3326,Z4921⟩⟩,⟨⟨⟨(R u65 Z22 65),Z5273,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R Z5839 u114 114),Z1121,Z1121⟩,⟨Z2047,Z7018,Z2047,Z2047⟩,Z3931⟩,⟨⟨Z291,(R Z5412 u120 120),Z291,Z291⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z6264,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u80 Z2499 80),(R (R Z7357 u28 28) u104 104),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z4439⟩,⟨⟨(R Z540 u79 79),Z5538,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6672,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2955 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4800⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1829,(R Z6847 u28 28),Z1829,Z1829⟩,Z3385,(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5303 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),Z5996,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7120 u74 74),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z4084⟩,⟨⟨(R u71 Z321 71),(R Z5440 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,Z6408,Z1392,Z1392⟩,⟨(R (R Z2634 u52 52) u179 179),Z7535,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R (R Z4590 u43 43) u107 107)⟩,⟨⟨(R u80 Z589 80),(R Z5577 u115 115),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u1 Z1668 1),(R (R Z6738 u28 28) u74 74),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7777 u104 104),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4833 u115 115)⟩,⟨⟨(R u84 Z902 84),Z5728,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1911,(R Z6875 u104 104),Z1911,Z1911⟩,Z3446,(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5346 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1204 u20 20),(R Z6084 u104 104),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u124 Z2284 124),(R Z7159 u74 74),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z4263⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5470 u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z6484 u85 85),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R Z2770 u85 85),(R Z7623 u104 104),(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4659⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5619 u43 43) u107 107) u114 114),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1715,(R Z6794 u85 85),Z1715,Z1715⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z4862 u114 114)⟩,⟨⟨(R u84 Z1002 84),(R Z5768 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,(R Z6898 u74 74),Z1957,Z1957⟩,Z3546,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R (R (R Z5804 u43 43) u107 107) u114 114) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6987 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3690⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5383 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z6208,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2449 u79 79) u107 107),Z7265,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,(R (R Z4388 u43 43) u107 107)⟩,⟨⟨Z453,Z5513,Z453,Z453⟩,⟨Z1559,Z6600,Z1559,Z1559⟩,⟨Z2888,(R Z7734 u28 28),Z2888,Z2888⟩,(R (R Z4775 u43 43) u107 107)⟩,⟨⟨(R u80 Z803 80),(R (R Z5667 u100 100) u115 115),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1790 u43 43),Z6832,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3353,Z4937⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5279 u43 43) u107 107) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R (R Z5854 u114 114) u115 115) u120 120),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2054,(R Z7044 u74 74),Z2054,Z2054⟩,Z4011⟩,⟨⟨Z295,Z5423,Z295,Z295⟩,⟨Z1359,Z6284,Z1359,Z1359⟩,⟨(R u57 Z2512 57),(R Z7491 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z4479 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5545 u114 114),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6708,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2959 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4805⟩,⟨⟨(R u65 Z853 65),(R (R Z5708 u43 43) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z6851 u104 104),Z1871,Z1871⟩,Z3412,Z4984⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5314,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z6016,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R (R Z7130 u28 28) u74 74),Z2164,Z2164⟩,(R Z4100 u114 114)⟩,⟨⟨(R u71 Z328 71),(R (R Z5448 u100 100) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1425 84),Z6428,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2735,(R Z7588 u28 28),Z2735,Z2735⟩,(R (R Z4595 u43 43) u107 107)⟩,⟨⟨Z599,(R Z5588 u100 100),Z599,Z599⟩,⟨(R u1 Z1678 1),(R Z6744 u74 74),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u124 (R Z3120 u122 122) 124),(R Z7790 u104 104),(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩,(R (R (R Z4840 u43 43) u100 100) u107 107)⟩,⟨⟨(R Z938 u20 20),(R Z5739 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1921,(R Z6885 u74 74),Z1921,Z1921⟩,Z3489,(R Z5047 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5353 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1213 84),(R Z6128 u74 74),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2306,Z7204,Z2306,Z2306⟩,Z4275⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5476 u43 43) u107 107) u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1458,Z6508,Z1458,Z1458⟩,⟨(R u126 Z2818 126),(R (R Z7648 u28 28) u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z657,Z5625,Z657,Z657⟩,⟨Z1726,Z6800,Z1726,Z1726⟩,(R u126 (R u124 Z3302 124) 126),(R (R Z4868 u43 43) u107 107)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5775 u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6906,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3613,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5260,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,(R Z5818 u115 115),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z6994 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3818⟩,⟨⟨Z247,(R (R (R Z5387 u43 43) u107 107) u120 120),Z247,Z247⟩,⟨Z1282,Z6224,Z1282,Z1282⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z7283 u104 104),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z4405⟩,⟨⟨Z462,(R Z5518 u120 120),Z462,Z462⟩,⟨Z1580,Z6620,Z1580,Z1580⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7738 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4787 u100 100)⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6838,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z3372,(R (R Z4943 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5286 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),(R Z5960 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R (R Z7058 u28 28) u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z4019⟩,⟨⟨(R u7 Z302 7),(R Z5428 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1375,Z6360,Z1375,Z1375⟩,⟨(R u121 Z2551 121),(R Z7512 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4527⟩,⟨⟨Z555,(R (R (R Z5554 u43 43) u107 107) u115 115),Z555,Z555⟩,⟨(R u80 Z1642 80),(R Z6719 u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2963 121),(R (R Z7762 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4813⟩,⟨⟨Z882,Z5713,Z882,Z882⟩,⟨Z1893,(R Z6858 u104 104),Z1893,Z1893⟩,Z3422,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5321 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z6048,Z1182,Z1182⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R Z7134 u28 28) u74 74),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,Z4211⟩,⟨⟨Z334,Z5456,Z334,Z334⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z6452 u85 85),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7592 u28 28) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R (R Z4604 u43 43) u107 107) u115 115)⟩,⟨⟨Z621,(R (R Z5599 u43 43) u107 107),Z621,Z621⟩,⟨(R u65 Z1695 65),Z6755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z3195 126),Z7799,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4846 u100 100) u120 120)⟩,⟨⟨(R u84 Z945 84),(R (R Z5754 u43 43) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R Z6890 u74 74),Z1925,Z1925⟩,Z3503,Z5200⟩⟩,⟨⟨⟨Z156,Z5363,Z156,Z156⟩,⟨(R Z1232 u120 120),(R Z6148 u74 74),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7238 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4299⟩,⟨⟨(R u1 Z396 1),(R Z5483 u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6532,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2827 63),(R Z7688 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4734⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5639 u114 114),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1743,(R Z6808 u28 28),Z1743,Z1743⟩,Z3318,(R (R Z4872 u43 43) u107 107)⟩,⟨⟨(R u84 Z1010 84),(R Z5783 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,(R Z6922 u28 28),Z1977,Z1977⟩,Z3641,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5269,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5825 u114 114) u120 120),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2036,(R Z6998 u28 28),Z2036,Z2036⟩,Z3866⟩,⟨⟨Z270,(R Z5400 u120 120),Z270,Z270⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6248 u85 85),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7353 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4411 u120 120)⟩,⟨⟨(R Z517 u43 43),(R (R Z5527 u100 100) u115 115),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1600 u79 79),Z6644,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u57 Z2946 57),(R Z7744 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4793 u114 114)⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z6842 u28 28),Z1822,Z1822⟩,Z3378,Z4956⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5292 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),Z5980,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R (R Z7102 u74 74) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z4067⟩,⟨⟨(R u7 Z314 7),Z5435,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1388,Z6380,Z1388,Z1388⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7526 u28 28) u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨(R u80 Z579 80),(R Z5563 u120 120),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1654 u94 94),Z6725,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7769,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4828⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5719 u43 43) u107 107) u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1900,Z6865,Z1900,Z1900⟩,Z3428,(R (R (R Z5024 u43 43) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R Z6064 u28 28),Z1197,Z1197⟩,⟨Z2257,(R (R Z7147 u74 74) u104 104),Z2257,Z2257⟩,(R Z4236 u115 115)⟩,⟨⟨(R u7 Z340 7),Z5466,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u124 Z1433 124),(R Z6468 u85 85),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2751,Z7601,Z2751,Z2751⟩,Z4633⟩,⟨⟨Z632,Z5610,Z632,Z632⟩,⟨(R u65 Z1703 65),Z6760,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z3228 63),Z7827,(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R Z4854 u115 115)⟩,⟨⟨(R u84 Z998 84),(R (R (R Z5758 u43 43) u107 107) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6894 u74 74),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3519,Z5209⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5370 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u57 Z1245 57),Z6172,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,(R Z7251 u28 28),Z2336,Z2336⟩,Z4339⟩,⟨⟨(R u65 Z424 65),Z5490,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R (R Z6552 u28 28) u104 104),Z1485,Z1485⟩,⟨(R u63 Z2839 63),(R Z7694 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4742 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z5653 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6813 u104 104),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3322,(R Z4886 u120 120)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5792 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1987 7),Z6967,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3647,(R Z5235 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5243,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1030,(R (R (R Z5799 u43 43) u107 107) u120 120),Z1030,Z1030⟩,⟨(R u7 Z1996 7),(R Z6979 u85 85),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3665⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5378,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z6196 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,Z7257,Z2401,Z2401⟩,Z4371⟩,⟨⟨(R Z436 u74 74),(R Z5499 u115 115),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1553,Z6580,Z1553,Z1553⟩,⟨(R (R Z2875 u120 120) u127 127),Z7714,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4768⟩,⟨⟨(R u80 Z798 80),(R (R Z5660 u100 100) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1771,(R Z6829 u28 28),Z1771,Z1771⟩,Z3328,Z4927⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5274 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5840 u114 114) u120 120),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z2048,(R Z7027 u104 104),Z2048,Z2048⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨Z292,(R Z5419 u100 100),Z292,Z292⟩,⟨Z1341,Z6268,Z1341,Z1341⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7358 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4443⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z5539 u120 120),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1606,(R Z6680 u104 104),Z1606,Z1606⟩,⟨(R u121 Z2956 121),(R Z7750 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4801 u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R Z5698 u100 100) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z6848,Z1831,Z1831⟩,Z3386,(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5304 u115 115) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),Z6004,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z7123 u74 74) u104 104),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u71 Z322 71),(R Z5444 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,(R Z6412 u28 28),Z1393,Z1393⟩,⟨(R (R Z2635 u52 52) u179 179),Z7542,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R (R Z4591 u43 43) u107 107)⟩,⟨⟨(R u80 Z590 80),(R (R Z5578 u115 115) u120 120),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u1 Z1672 1),(R Z6739 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z7778,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4835 u120 120)⟩,⟨⟨(R u84 Z904 84),(R Z5729 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1914,Z6878,Z1914,Z1914⟩,Z3447,(R Z5037 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5348,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u20 20),Z6092,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u124 Z2287 124),(R (R Z7163 u74 74) u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z4267 u100 100)⟩,⟨⟨(R u71 Z363 71),(R (R Z5473 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u124 Z1439 124),(R Z6492 u85 85),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R Z2771 u85 85),(R (R Z7633 u28 28) u85 85),(R Z2771 u85 85),(R Z2771 u85 85)⟩,(R Z4662 u120 120)⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5620 u43 43) u107 107) u115 115),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1718,Z6795,Z1718,Z1718⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z4863 u115 115)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5769 u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1960,(R Z6900 u74 74),Z1960,Z1960⟩,Z3547,(R Z5216 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5254 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1047,(R (R (R Z5807 u43 43) u107 107) u115 115),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z6988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3691⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5384 u43 43) u107 107) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z6212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7273 u104 104),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z4391⟩,⟨⟨Z456,(R Z5515 u114 114),Z456,Z456⟩,⟨(R u63 Z1560 63),Z6604,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7735 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4779 u115 115)⟩,⟨⟨(R u80 Z804 80),(R Z5668 u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1791 u43 43),Z6833,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3355,Z4939⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5280 u43 43) u107 107) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R (R Z5857 u114 114) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2055,(R Z7046 u74 74),Z2055,Z2055⟩,Z4012⟩,⟨⟨Z296,(R Z5425 u114 114),Z296,Z296⟩,⟨(R (R Z1363 u28 28) u155 155),Z6292,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2515 57),(R (R Z7502 u28 28) u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R (R Z4480 u43 43) u100 100) u107 107)⟩,⟨⟨Z546,(R (R Z5551 u43 43) u107 107),Z546,Z546⟩,⟨Z1637,(R Z6713 u74 74),Z1637,Z1637⟩,⟨(R u121 Z2960 121),(R Z7755 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4807 u114 114)⟩,⟨⟨(R Z859 u85 85),Z5709,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1879,Z6852,Z1879,Z1879⟩,Z3413,Z5013⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5317,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),Z6020,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7131 u28 28) u74 74),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z4107⟩,⟨⟨(R u71 Z329 71),(R Z5450 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1426,(R Z6432 u104 104),Z1426,Z1426⟩,⟨Z2738,(R Z7589 u28 28),Z2738,Z2738⟩,(R (R Z4596 u43 43) u107 107)⟩,⟨⟨Z609,(R (R (R Z5589 u43 43) u100 100) u107 107),Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z6747 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7793,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4842 u100 100)⟩,⟨⟨(R Z940 u20 20),(R (R Z5740 u114 114) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1922,(R Z6887 u74 74),Z1922,Z1922⟩,Z3498,(R (R Z5048 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1219 84),(R (R Z6132 u28 28) u74 74),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,(R Z7205 u28 28),Z2310,Z2310⟩,Z4276⟩,⟨⟨Z387,(R (R Z5477 u43 43) u107 107),Z387,Z387⟩,⟨Z1459,Z6512,Z1459,Z1459⟩,⟨(R (R Z2821 u114 114) u120 120),(R (R Z7649 u28 28) u85 85),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,(R Z4695 u115 115)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5628,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1729,Z6802,Z1729,Z1729⟩,(R u126 (R u124 Z3303 124) 126),(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5776 u114 114) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6907 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3633,(R Z5223 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5261,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,(R Z5820 u120 120),Z1079,Z1079⟩,⟨(R Z2024 u104 104),(R Z6995 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3821⟩,⟨⟨Z267,(R Z5391 u114 114),Z267,Z267⟩,⟨Z1288,Z6232,Z1288,Z1288⟩,⟨Z2454,(R Z7322 u28 28),Z2454,Z2454⟩,Z4406⟩,⟨⟨Z499,(R Z5521 u100 100),Z499,Z499⟩,⟨Z1581,Z6628,Z1581,Z1581⟩,⟨(R u57 Z2939 57),(R Z7741 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4788⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R (R (R Z5674 u43 43) u100 100) u107 107) u114 114),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z6839 u28 28),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z3373,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5287 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),Z5964,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R (R Z7085 u28 28) u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z4055⟩,⟨⟨(R u7 Z304 7),(R Z5431 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1378,(R Z6364 u28 28),Z1378,Z1378⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7522 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R Z4531 u114 114)⟩,⟨⟨Z561,Z5559,Z561,Z561⟩,⟨(R u80 Z1649 80),Z6720,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7763 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4814 u100 100)⟩,⟨⟨Z883,(R Z5714 u120 120),Z883,Z883⟩,⟨Z1894,Z6859,Z1894,Z1894⟩,Z3424,(R (R Z5021 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5323,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,Z6052,Z1184,Z1184⟩,⟨Z2242,(R (R Z7136 u28 28) u74 74),Z2242,Z2242⟩,(R (R Z4218 u43 43) u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z5458 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u124 Z1430 124),(R (R Z6456 u28 28) u85 85),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7593 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4608 u43 43) u107 107)⟩,⟨⟨Z623,(R Z5602 u114 114),Z623,Z623⟩,⟨(R u65 Z1698 65),Z6757,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z3197 126),(R Z7808 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4849⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5755 u43 43) u107 107) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,(R (R Z6891 u28 28) u74 74),Z1928,Z1928⟩,Z3505,(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5364 u43 43) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,(R (R Z6152 u74 74) u104 104),Z1235,Z1235⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7248 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u1 Z398 1),Z5484,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6536 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2830 63),(R Z7690 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4736⟩,⟨⟨(R u7 Z716 7),(R (R Z5640 u114 114) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6810,Z1756,Z1756⟩,Z3319,(R (R (R Z4873 u43 43) u107 107) u120 120)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5789 u43 43) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1981 7),(R Z6949 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3642,(R Z5230 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5828 u115 115),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2041,(R Z7000 u28 28),Z2041,Z2041⟩,Z3868⟩,⟨⟨Z272,(R (R Z5403 u114 114) u115 115),Z272,Z272⟩,⟨(R (R Z1336 u94 94) u122 122),Z6252,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z7354 u28 28),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z4427⟩,⟨⟨(R Z518 u43 43),Z5532,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6652,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2947 57),(R Z7745 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4794 u115 115)⟩,⟨⟨(R u1 Z817 1),(R (R Z5681 u100 100) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R (R Z6843 u28 28) u104 104),Z1823,Z1823⟩,Z3380,(R (R Z4957 u43 43) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5293 u115 115),Z35,Z35⟩,⟨(R u7 Z1145 7),(R Z5984 u85 85),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R (R (R Z7108 u28 28) u74 74) u85 85),Z2136,Z2136⟩,Z4071⟩,⟨⟨(R u7 Z317 7),(R Z5437 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,(R Z6384 u104 104),Z1389,Z1389⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7527 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4556 u43 43) u107 107)⟩,⟨⟨Z580,(R Z5566 u114 114),Z580,Z580⟩,⟨Z1659,(R Z6726 u104 104),Z1659,Z1659⟩,⟨(R u57 Z3033 57),(R Z7771 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4829 u43 43) u107 107)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5720 u43 43) u107 107) u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,Z6866,Z1902,Z1902⟩,Z3430,(R (R Z5025 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5334 u114 114),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1198,Z6068,Z1198,Z1198⟩,⟨Z2260,(R Z7148 u74 74),Z2260,Z2260⟩,Z4239⟩,⟨⟨(R u7 Z341 7),(R Z5467 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1434 84),(R Z6472 u85 85),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2766,Z7608,Z2766,Z2766⟩,(R Z4639 u120 120)⟩,⟨⟨Z635,(R Z5611 u114 114),Z635,Z635⟩,⟨(R u65 Z1704 65),Z6763,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z3229 63),Z7829,(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4856 u120 120)⟩,⟨⟨(R u84 Z999 84),(R Z5763 u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6895 u74 74),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3521,Z5211⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5373 u43 43) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1248 57),Z6180,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),(R (R Z7252 u28 28) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z4342⟩,⟨⟨(R u65 Z427 65),(R Z5491 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6560 u28 28),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u63 Z2842 63),(R Z7696 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4743⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5654 u43 43) u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6814,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3323,(R (R Z4889 u114 114) u115 115)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5793 u43 43) u107 107) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1990 7),(R (R Z6972 u28 28) u85 85),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3649,(R (R Z5238 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5244 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R (R (R (R Z5802 u43 43) u107 107) u114 114) u115 115),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z6981 u85 85),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3670⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5379 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),Z6200,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2404 63),Z7261,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4379⟩,⟨⟨Z446,(R Z5509 u100 100),Z446,Z446⟩,⟨Z1554,(R Z6584 u104 104),Z1554,Z1554⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z7723 u104 104),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,Z4773⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1787 u43 43),Z6830,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3351,(R (R Z4928 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5277 u43 43) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5843 u115 115),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2052,Z7033,Z2052,Z2052⟩,Z3976⟩,⟨⟨Z293,Z5420,Z293,Z293⟩,⟨Z1352,Z6272,Z1352,Z1352⟩,⟨Z2507,(R Z7359 u28 28),Z2507,Z2507⟩,(R Z4459 u120 120)⟩,⟨⟨(R Z543 u107 107),(R (R Z5542 u43 43) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6688 u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2957 121),(R Z7751 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4803⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5699 u100 100) u115 115) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z6849,Z1833,Z1833⟩,Z3388,Z4981⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5307 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),Z6008,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7128 u28 28) u74 74),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1421,Z6416,Z1421,Z1421⟩,⟨Z2719,(R (R Z7568 u28 28) u85 85),Z2719,Z2719⟩,(R (R Z4592 u43 43) u107 107)⟩,⟨⟨(R u80 Z591 80),(R Z5581 u120 120),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u1 Z1674 1),(R Z6741 u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7781,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R Z4838 u100 100)⟩,⟨⟨(R Z915 u114 114),(R Z5732 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1919,Z6880,Z1919,Z1919⟩,Z3449,(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5349 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u20 20),Z6100,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z7178 u28 28),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z4271⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5474 u43 43) u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u124 (R u84 Z1440 84) 124),(R Z6496 u28 28),(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,⟨(R u126 Z2806 126),(R (R Z7645 u28 28) u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4663 u120 120)⟩,⟨⟨(R Z651 u79 79),(R (R Z5621 u43 43) u107 107),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1723,(R Z6796 u28 28),Z1723,Z1723⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z4864⟩,⟨⟨(R u84 Z1004 84),Z5770,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1969,Z6903,Z1969,Z1969⟩,Z3550,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5258,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R (R (R (R Z5808 u43 43) u107 107) u115 115) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z6992 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3696⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5385 u43 43) u107 107) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),(R Z6216 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2451 u79 79) u127 127),Z7274,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z4392⟩,⟨⟨Z459,(R Z5516 u115 115),Z459,Z459⟩,⟨(R u63 Z1566 63),(R Z6612 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z7736 u28 28) u104 104),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4781 u120 120)⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z5669 u100 100) u120 120),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6834 u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3357,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5281 u43 43) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R Z5863 u115 115) u120 120),Z1129,Z1129⟩,⟨Z2083,(R Z7047 u74 74),Z2083,Z2083⟩,(R (R Z4014 u43 43) u107 107)⟩,⟨⟨Z297,(R Z5426 u115 115),Z297,Z297⟩,⟨Z1372,Z6352,Z1372,Z1372⟩,⟨(R u57 Z2518 57),(R Z7505 u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4520 u43 43) u107 107)⟩,⟨⟨Z548,(R (R Z5552 u43 43) u107 107),Z548,Z548⟩,⟨(R u80 Z1638 80),Z6717,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2961 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4808 u115 115)⟩,⟨⟨Z864,(R Z5711 u114 114),Z864,Z864⟩,⟨Z1885,Z6855,Z1885,Z1885⟩,Z3415,(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5318 u43 43) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z6028,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z7132 u28 28) u74 74) u104 104),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R Z4111 u120 120)⟩,⟨⟨(R u71 Z332 71),Z5454,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u124 Z1427 124),Z6440,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7590 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R (R Z4599 u43 43) u107 107) u114 114)⟩,⟨⟨Z615,(R (R Z5592 u100 100) u114 114),Z615,Z615⟩,⟨(R u65 Z1692 65),Z6753,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7795,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R Z942 u20 20),(R Z5743 u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,(R Z6888 u74 74),Z1923,Z1923⟩,Z3500,Z5197⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5355 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1220 84),(R Z6136 u74 74),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2313,(R Z7217 u28 28),Z2313,Z2313⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5478 u43 43) u107 107) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z6516 u104 104),Z1461,Z1461⟩,⟨Z2825,(R (R Z7651 u28 28) u85 85),Z2825,Z2825⟩,(R Z4709 u120 120)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5629 u120 120),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1734,(R Z6806 u85 85),Z1734,Z1734⟩,(R u126 Z3306 126),(R (R (R Z4870 u43 43) u107 107) u114 114)⟩,⟨⟨(R u84 Z1008 84),(R Z5779 u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1975 u110 110),Z6908,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3635,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5262 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z5823 u114 114) u115 115),Z1082,Z1082⟩,⟨Z2031,(R (R Z6996 u28 28) u104 104),Z2031,Z2031⟩,Z3823⟩,⟨⟨Z268,(R Z5392 u115 115),Z268,Z268⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6240,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7333 u28 28) u85 85),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4407⟩,⟨⟨Z514,(R (R (R Z5523 u43 43) u100 100) u107 107),Z514,Z514⟩,⟨Z1584,Z6632,Z1584,Z1584⟩,⟨(R u57 Z2940 57),(R Z7742 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4789⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R (R (R Z5675 u43 43) u100 100) u107 107) u115 115),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1819,(R Z6840 u28 28),Z1819,Z1819⟩,Z3375,(R Z4947 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),Z5968,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z7087 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z4059⟩,⟨⟨(R u7 Z308 7),Z5432,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1381,Z6368,Z1381,Z1381⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7523 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4539⟩,⟨⟨(R u80 Z577 80),(R Z5561 u115 115),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1651 80),(R Z6721 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z3018,(R Z7765 u28 28),Z3018,Z3018⟩,(R (R Z4817 u43 43) u107 107)⟩,⟨⟨Z884,(R (R Z5717 u43 43) u107 107),Z884,Z884⟩,⟨Z1895,Z6863,Z1895,Z1895⟩,Z3425,(R (R Z5022 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5324 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,(R Z6056 u85 85),Z1191,Z1191⟩,⟨Z2253,(R (R Z7140 u74 74) u104 104),Z2253,Z2253⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨(R u7 Z337 7),(R Z5461 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1431 84),(R Z6460 u85 85),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2746,(R Z7594 u28 28),Z2746,Z2746⟩,(R (R (R Z4610 u43 43) u107 107) u120 120)⟩,⟨⟨Z625,(R Z5605 u120 120),Z625,Z625⟩,⟨(R u65 Z1700 65),Z6758,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z3201 126),(R Z7823 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4852⟩,⟨⟨(R Z969 u115 115),(R (R (R Z5756 u43 43) u107 107) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1931,(R Z6892 u74 74),Z1931,Z1931⟩,Z3506,(R Z5205 u120 120)⟩⟩,⟨⟨⟨Z163,(R Z5367 u114 114),Z163,Z163⟩,⟨(R u57 Z1239 57),(R Z6160 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7249 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨(R u1 Z404 1),(R Z5485 u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6544 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2832,(R (R Z7692 u28 28) u104 104),Z2832,Z2832⟩,Z4738⟩,⟨⟨(R u7 Z719 7),(R Z5643 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6811,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3320,(R Z4877 u114 114)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5790 u43 43) u107 107) u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1984 7),(R Z6959 u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3644,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5271 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5829 u115 115) u120 120),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2042,Z7008,Z2042,Z2042⟩,Z3895⟩,⟨⟨Z287,(R (R Z5405 u114 114) u120 120),Z287,Z287⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z6256 u28 28),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u80 Z2487 80),(R Z7355 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,(R (R Z4434 u43 43) u107 107)⟩,⟨⟨(R Z519 u43 43),Z5534,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z6656 u104 104),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7747 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4796 u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6844 u28 28),Z1825,Z1825⟩,Z3382,Z4958⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5295 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z5988,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R (R Z7110 u74 74) u85 85),Z2151,Z2151⟩,Z4079⟩,⟨⟨(R u71 Z318 71),(R Z5438 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,Z6400,Z1390,Z1390⟩,⟨Z2630,(R Z7528 u28 28),Z2630,Z2630⟩,Z4561⟩,⟨⟨Z581,Z5568,Z581,Z581⟩,⟨(R u1 Z1663 1),Z6727,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7772,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,Z4830⟩,⟨⟨(R u84 Z892 84),(R (R Z5721 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1903,Z6870,Z1903,Z1903⟩,Z3443,(R (R (R Z5026 u43 43) u107 107) u120 120)⟩⟩,⟨⟨⟨Z88,Z5342,Z88,Z88⟩,⟨Z1202,Z6076,Z1202,Z1202⟩,⟨(R u124 Z2280 124),(R (R Z7153 u74 74) u104 104),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z4240⟩,⟨⟨(R u7 Z344 7),(R Z5468 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u124 (R u84 Z1435 84) 124),(R (R Z6476 u85 85) u104 104),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R Z2767 u85 85),(R Z7613 u104 104),(R Z2767 u85 85),(R Z2767 u85 85)⟩,(R Z4640 u120 120)⟩,⟨⟨Z644,(R (R Z5617 u43 43) u107 107),Z644,Z644⟩,⟨Z1706,(R Z6769 u28 28),Z1706,Z1706⟩,⟨(R u63 Z3230 63),(R Z7843 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩,(R (R Z4859 u43 43) u107 107)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5764,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6896 u74 74) u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3524,(R (R Z5213 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5375,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1254 57),Z6184,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2344 u110 110),(R Z7253 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z4343⟩,⟨⟨(R u65 Z428 65),(R (R Z5494 u114 114) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6568 u28 28),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2848,Z7701,Z2848,Z2848⟩,(R Z4745 u114 114)⟩,⟨⟨(R u7 Z725 7),(R (R Z5657 u100 100) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6818 u85 85),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3324,(R Z4890 u114 114)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5796 u43 43) u107 107) u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1992 7),(R Z6973 u85 85),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3651,Z5239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5247 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,(R (R (R Z5803 u43 43) u107 107) u114 114),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R Z6982 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3689⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5382 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z6204,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2429,Z7264,Z2429,Z2429⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨Z452,(R (R Z5512 u43 43) u107 107),Z452,Z452⟩,⟨(R u63 Z1557 63),Z6592,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7733 u28 28),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4774⟩,⟨⟨(R u80 Z800 80),(R (R Z5666 u100 100) u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1788,Z6831,Z1788,Z1788⟩,Z3352,(R Z4932 u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5278 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5853 u114 114) u115 115),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z2053,(R (R Z7043 u28 28) u74 74),Z2053,Z2053⟩,Z3988⟩,⟨⟨Z294,(R (R Z5422 u43 43) u107 107),Z294,Z294⟩,⟨Z1358,(R Z6276 u104 104),Z1358,Z1358⟩,⟨(R u57 Z2509 57),(R Z7361 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z5544,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6700,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2958 121),(R Z7753 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4804 u43 43) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z5702 u100 100) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z6850,Z1836,Z1836⟩,Z3390,Z4983⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5313,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),(R Z6012 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7129 u28 28) u74 74),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z4092⟩,⟨⟨(R u71 Z326 71),(R Z5446 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1422 84),Z6424,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2731,(R Z7578 u28 28),Z2731,Z2731⟩,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨(R Z596 u74 74),(R Z5587 u100 100),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u1 Z1677 1),(R (R Z6743 u74 74) u104 104),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7787 u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4839 u100 100)⟩,⟨⟨Z917,(R (R Z5738 u114 114) u115 115),Z917,Z917⟩,⟨Z1920,(R Z6884 u74 74),Z1920,Z1920⟩,Z3488,(R (R Z5044 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5352 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1209 84),(R (R Z6124 u74 74) u85 85),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,(R Z7203 u85 85),Z2295,Z2295⟩,Z4272⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5475 u43 43) u107 107) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,Z6500,Z1447,Z1447⟩,⟨(R u126 Z2807 126),(R (R (R Z7647 u28 28) u85 85) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4679 u114 114)⟩,⟨⟨Z652,(R (R (R Z5622 u43 43) u107 107) u120 120),Z652,Z652⟩,⟨Z1724,Z6799,Z1724,Z1724⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z4865 u120 120)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5771 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6905 u85 85),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3611,(R Z5219 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5259 u43 43) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R (R (R Z5811 u43 43) u107 107) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z6993 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3756⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5386 u43 43) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),Z6220,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z7279,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,(R Z4402 u115 115)⟩,⟨⟨Z461,Z5517,Z461,Z461⟩,⟨Z1574,Z6616,Z1574,Z1574⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7737 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4784⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6835,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3359,Z4942⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5282 u43 43) u107 107) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),Z5956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z7048 u74 74) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z4016 u43 43) u107 107)⟩,⟨⟨Z298,Z5427,Z298,Z298⟩,⟨Z1373,(R Z6356 u85 85),Z1373,Z1373⟩,⟨(R u121 Z2550 121),(R Z7509 u85 85),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4523⟩,⟨⟨Z550,(R (R (R Z5553 u43 43) u107 107) u114 114),Z550,Z550⟩,⟨(R u80 Z1640 80),Z6718,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2962 121),(R (R Z7760 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4810 u120 120)⟩,⟨⟨Z873,(R Z5712 u115 115),Z873,Z873⟩,⟨Z1888,Z6856,Z1888,Z1888⟩,Z3417,(R Z5016 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1177 u85 85),Z6040,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z7133 u28 28) u74 74),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R Z4206 u100 100)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5455 u43 43) u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1428 84),Z6448,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7591 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R (R Z4603 u43 43) u107 107) u115 115)⟩,⟨⟨Z620,Z5598,Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z6754 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7798 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4844 u100 100) u115 115)⟩,⟨⟨Z943,(R (R Z5753 u43 43) u107 107),Z943,Z943⟩,⟨Z1924,(R (R Z6889 u74 74) u85 85),Z1924,Z1924⟩,Z3501,Z5198⟩⟩,⟨⟨⟨Z141,(R Z5359 u100 100),Z141,Z141⟩,⟨(R u84 Z1225 84),(R Z6144 u74 74),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7227 u85 85),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u1 Z392 1),(R Z5482 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,Z6524,Z1464,Z1464⟩,⟨Z2826,(R Z7659 u85 85),Z2826,Z2826⟩,(R Z4711 u120 120)⟩,⟨⟨(R u80 Z680 80),(R Z5632 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1735,Z6807,Z1735,Z1735⟩,Z3317,(R (R (R Z4871 u43 43) u107 107) u115 115)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5780 u115 115) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6920 u85 85),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3637,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5268 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5824 u114 114),Z1088,Z1088⟩,⟨Z2035,(R Z6997 u28 28),Z2035,Z2035⟩,Z3854⟩,⟨⟨Z269,(R Z5394 u120 120),Z269,Z269⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6244,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R Z7338 u85 85) u104 104),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z4408⟩,⟨⟨(R Z515 u43 43),(R Z5524 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1590,(R Z6636 u104 104),Z1590,Z1590⟩,⟨(R u57 Z2945 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4790 u43 43) u107 107)⟩,⟨⟨Z811,(R (R (R Z5676 u43 43) u100 100) u107 107),Z811,Z811⟩,⟨Z1820,(R Z6841 u28 28),Z1820,Z1820⟩,Z3376,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5289 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z5976,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R (R Z7097 u28 28) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z4060⟩,⟨⟨(R u7 Z309 7),(R (R Z5434 u43 43) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1384,Z6376,Z1384,Z1384⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7524 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4543 u120 120)⟩,⟨⟨(R u80 Z578 80),Z5562,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1652 80),Z6724,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7767 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4821 u115 115)⟩,⟨⟨(R Z885 u20 20),(R (R Z5718 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,(R Z6864 u104 104),Z1897,Z1897⟩,Z3427,(R (R (R Z5023 u43 43) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,Z6060,Z1196,Z1196⟩,⟨Z2255,(R Z7141 u74 74),Z2255,Z2255⟩,Z4227⟩,⟨⟨(R u7 Z338 7),(R (R Z5464 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1432,(R Z6464 u85 85),Z1432,Z1432⟩,⟨Z2748,(R Z7596 u28 28),Z2748,Z2748⟩,(R (R (R Z4611 u43 43) u107 107) u120 120)⟩,⟨⟨Z631,(R (R Z5608 u43 43) u107 107),Z631,Z631⟩,⟨(R u65 Z1701 65),(R Z6759 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z7824 u104 104),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩,(R Z4853 u114 114)⟩,⟨⟨(R u84 Z997 84),(R (R Z5757 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,(R Z6893 u74 74),Z1937,Z1937⟩,Z3517,Z5208⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5368 u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1242 57),(R Z6168 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,(R Z7250 u28 28),Z2334,Z2334⟩,(R (R Z4336 u43 43) u107 107)⟩,⟨⟨(R u1 Z405 1),(R Z5488 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6548 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2836 63),(R Z7693 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4739 u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z5647 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z6812,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3321,(R Z4878 u115 115)⟩,⟨⟨(R u84 Z1013 84),(R (R (R Z5791 u43 43) u107 107) u115 115),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),(R Z6961 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3645,(R Z5232 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5272 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5832 u120 120),Z1114,Z1114⟩,⟨Z2044,(R Z7017 u104 104),Z2044,Z2044⟩,Z3915⟩,⟨⟨Z290,(R (R Z5409 u115 115) u120 120),Z290,Z290⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z6260,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u80 Z2490 80),(R Z7356 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨Z522,(R Z5536 u114 114),Z522,Z522⟩,⟨(R (R Z1604 u79 79) u127 127),Z6664,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2954 121),(R Z7748 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4799⟩,⟨⟨(R u1 Z828 1),(R (R Z5694 u100 100) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,(R Z6845 u28 28),Z1827,Z1827⟩,Z3384,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5300 u114 114) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),(R Z5992 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7118 u28 28) u74 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z4083⟩,⟨⟨(R u71 Z319 71),Z5439,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1391,(R Z6404 u85 85),Z1391,Z1391⟩,⟨Z2632,(R Z7530 u28 28),Z2632,Z2632⟩,Z4563⟩,⟨⟨Z582,(R (R Z5574 u114 114) u120 120),Z582,Z582⟩,⟨(R u1 Z1666 1),(R Z6737 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7775,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R Z4832 u114 114)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5722 u43 43) u107 107) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,(R Z6874 u104 104),Z1905,Z1905⟩,Z3445,Z5029⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5343 u43 43) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u20 20),Z6080,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2281,(R Z7154 u74 74),Z2281,Z2281⟩,(R Z4243 u120 120)⟩,⟨⟨(R u71 Z361 71),Z5469,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u124 Z1436 124),(R Z6480 u85 85),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2769 u85 85),Z7614,(R Z2769 u85 85),(R Z2769 u85 85)⟩,(R Z4651 u114 114)⟩,⟨⟨(R Z646 u79 79),(R (R Z5618 u43 43) u107 107),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1712,Z6772,Z1712,Z1712⟩,(R u63 Z3231 63),Z4860⟩,⟨⟨(R u84 Z1001 84),(R Z5765 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1956,(R Z6897 u74 74),Z1956,Z1956⟩,Z3545,Z5214⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5376 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 Z1265 121),(R Z6188 u85 85),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2345 u110 110),(R Z7254 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z4358 u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z5495 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6572,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z7708,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,(R Z4746 u115 115)⟩,⟨⟨(R u80 Z796 80),(R (R Z5658 u100 100) u115 115),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1765,(R (R Z6819 u28 28) u85 85),Z1765,Z1765⟩,Z3325,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5797 u43 43) u107 107) u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1993 7),(R Z6975 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3661,(R Z5241 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27071 ok27071)
