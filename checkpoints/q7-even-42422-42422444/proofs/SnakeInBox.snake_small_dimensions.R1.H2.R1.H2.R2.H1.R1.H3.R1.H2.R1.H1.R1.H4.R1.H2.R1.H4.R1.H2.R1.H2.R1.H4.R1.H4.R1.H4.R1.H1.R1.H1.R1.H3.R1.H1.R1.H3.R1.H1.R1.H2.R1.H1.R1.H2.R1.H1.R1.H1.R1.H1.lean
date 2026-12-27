import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900803493189877784) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 8855464078357723643962) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 137999044558874) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 130854232637502) (lf 2056371) (lf 2056371))) (node (node (lf 352267) (lf 1035911484293300248) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 8855464086054305038408) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 134702523875376) (lf 6107603027) (lf 6107603027)) (lf 3293449)) (node (node (lf 14161240211) (lf 125352782102556) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 8855464099248444571744) (lf 1466531) (lf 1466531)) (node (lf 69825498701903) (lf 1130534363252768862) (lf 69825498701903) (lf 69825498701903)) (lf 3252619)) (node (node (lf 120409073868947) (lf 1080980466318344244) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 1103472078054785036) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 828752500785184780) (lf 66528037642343) (lf 66528037642343)) (lf 1080969472745799744))) (node (node (node (lf 1204359) (lf 900803493190074392) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 9150503900445091135552) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336164282380) (lf 137999447277600) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121024600) (lf 111057654333510) (lf 8121024600) (lf 8121024600))) (node (node (lf 385041) (lf 112155286732828) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 954875279644983372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48384216432660) (lf 134703329247300) (lf 48384216432660) (lf 48384216432660)) (lf 3277079)) (node (node (lf 116558232961156) (lf 837764097147093036) (lf 116558232961156) (lf 116558232961156)) (node (lf 11946737814) (lf 1117018060370149476) (lf 11946737814) (lf 11946737814)) (node (lf 6510329888) (lf 675614717875765256) (lf 6510329888) (lf 6510329888)) (lf 1116976278524854279)) (node (node (lf 2214846487) (lf 126450951569460) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 137998105378828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177933) (lf 101165002375188) (lf 16175177933) (lf 16175177933)) (lf 1117004865827602439))) (node (node (node (lf 9463472261) (lf 8412580072309605793816) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 1026926276613275712) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 1130514568150859812) (lf 6375989319) (lf 6375989319)) (lf 1941725)) (node (node (lf 927837191354318982) (lf 900825483422728220) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 8486511196778003169364) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 16845045822) (lf 66526426865737) (lf 66526426865737)) (lf 3326247)) (node (node (lf 48929945346069) (lf 1035922479409578028) (lf 48929945346069) (lf 48929945346069)) (node (lf 34088820228122) (lf 1130485978969063432) (lf 34088820228122) (lf 34088820228122)) (node (lf 15369789635) (lf 74771488817160) (lf 15369789635) (lf 15369789635)) (lf 837764092583575559)) (node (node (lf 1318945) (lf 864793390150582330) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 137998641905684) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192058063) (lf 720660608680460314) (lf 132507192058063) (lf 132507192058063)) (lf 119855828156506))) (node (node (node (lf 1237127) (lf 9150539907251877609496) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 8412670170690432434248) (lf 1400875) (lf 1400875)) (node (lf 16174915785) (lf 134701315325990) (lf 16174915785) (lf 16174915785)) (lf 1157561459784024256)) (node (node (lf 1319057) (lf 981901273039798300) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 1080980467258097748) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350171) (lf 138003608223814) (lf 122610379350171) (lf 122610379350171)) (lf 3162439)) (node (node (lf 720660063086346376) (lf 1116998268757737524) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 134699301781512) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 6272559594774731063308) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 864793387331960839)) (node (node (lf 123708011454623) (lf 8412670162993851039802) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964805) (lf 137998776123414) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177905) (lf 87966836375584) (lf 16175177905) (lf 16175177905)) (lf 125352782102539)))) (node (node (node (node (lf 548869) (lf 1035911484024258584) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 9150620990736868098106) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 137999044771866) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126034062429536434) (lf 12348883032) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 80999653353768227677749252) (lf 1080947480969691160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8855473093253559795784) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 134701986136112) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 29139004497941) (lf 126452293746716) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 9150621011627589025888) (lf 29140480991253) (lf 29140480991253)) (node (lf 105785658228184424664121374) (lf 5682227753418909384712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 83571943637016)) (node (node (lf 119859250946194) (lf 1117012562409111604) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624713411) (lf 1103478675124649996) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 792710504929165324) (lf 62129454227529) (lf 62129454227529)) (lf 105562176995392))) (node (node (node (lf 1597587) (lf 1035911484024455192) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8486484164185122619456) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980237) (lf 137999447556128) (lf 13758980237) (lf 13758980237)) (node (lf 16712106168) (lf 130849266532422) (lf 16712106168) (lf 16712106168))) (node (node (lf 647215) (lf 7113965596) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 8855464088253328293964) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 138002266783818) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244315)) (node (node (lf 10256524826167014998022) (lf 9150485875051465343020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 2039993) (lf 9150666050922397696102) (lf 2039993) (lf 2039993)) (node (lf 15101321377) (lf 6493974564656153624584) (lf 15101321377) (lf 15101321377)) (lf 105557411463175)) (node (node (lf 4228112411) (lf 131948912394292) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1130488178797658132) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906480301) (lf 81369766608916) (lf 15906480301) (lf 15906480301)) (lf 1035944471588290644))) (node (node (node (lf 10000375941) (lf 8265042148516679974936) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 1035933475868033088) (lf 11879637129) (lf 11879637129)) (node (lf 1827023) (lf 1130534359360454692) (lf 1827023) (lf 1827023)) (lf 69826975096895)) (node (node (lf 3288473613) (lf 1116998268757737500) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1008922873220038740) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 134706147213374) (lf 53332287234073) (lf 53332287234073)) (lf 3178801)) (node (node (lf 18143619751945) (lf 94566456573996) (lf 18143619751945) (lf 18143619751945)) (node (lf 137451504287898) (lf 1130493675550572552) (lf 137451504287898) (lf 137451504287898)) (node (lf 1035953273856082082) (lf 882780300735184904) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116987273641295883)) (node (node (lf 53328528777241) (lf 7822320309438543102010) (lf 53328528777241) (lf 53328528777241)) (node (lf 7822338331541218279556) (lf 1103492969312894996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080995317645164718) (lf 84668301492250) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 123152416636939))) (node (node (node (lf 79791760533807327459983364) (lf 8855419023669752184856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 954873080621727816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174915729) (lf 134702523826218) (lf 16174915729) (lf 16174915729)) (lf 3219847)) (node (node (lf 1812111379) (lf 1117009263874179100) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1026940570264436826) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675162) (lf 138004682096710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293511)) (node (node (lf 828750302635262088) (lf 1035937872303685684) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362469408) (lf 134699301928968) (lf 4362469408) (lf 4362469408)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903)) (lf 1116994970222804999)) (node (node (lf 1008911880453079192) (lf 8265123232001670463546) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 48933166964745) (lf 137998776188950) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7231889378995314442276) (lf 974931) (lf 974931)) (lf 126452897923174)))) (node (node (node (node (lf 286739) (lf 7379472332187444281368) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 102263037968442) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532354) (lf 1130493677161185312) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523817079) (lf 5906153534) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 1116976278928293912) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299260428) (lf 1117002666804592712) (lf 26391299260428) (lf 26391299260428)) (node (lf 1728659) (lf 134701986283568) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 46732801187861) (lf 954857684640104492) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557064724) (lf 1117015861346893920) (lf 3557064724) (lf 3557064724)) (node (lf 15101321375) (lf 630578720528236552) (lf 15101321375) (lf 15101321375)) (lf 918817895927611416)) (node (node (lf 15944730714125) (lf 123152416636980) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 137998105034764) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61030076801099) (lf 909804095509413900) (lf 61030076801099) (lf 61030076801099)) (lf 1035937874518523976))) (node (node (node (lf 872488965) (lf 83571339853848) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 981890280339488832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480325) (lf 1103478676735262756) (lf 15906480325) (lf 15906480325)) (lf 2105595)) (node (node (lf 1433745) (lf 900822184887795740) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1117004865827848268) (lf 4228243499) (lf 4228243499)) (node (lf 1818834) (lf 16845832296) (lf 1818834) (lf 1818834)) (lf 3277089)) (node (node (lf 10268893331) (lf 8412697176895033917484) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 131949851967594) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564941984) (lf 747672310840082440) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 119852807454731)) (node (node (lf 6375858207) (lf 131949851967540) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1103473178103300116) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929871) (lf 747680006213517334) (lf 62129856929871) (lf 62129856929871)) (lf 1117009263874179083))) (node (node (node (lf 13221666949) (lf 9150485864056349065240) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 9150666030031676768320) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 137999849865254) (lf 16040845519) (lf 16040845519)) (lf 69826907979838)) (node (node (lf 9731940489) (lf 1026930672914726940) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1026937271729553492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 134703328460868) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 88520954929301) (lf 981886979388424244) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956091) (lf 1103478674856214536) (lf 69823350956091) (lf 69823350956091)) (node (lf 57181383442468) (lf 999873890375893000) (lf 57181383442468) (lf 57181383442468)) (lf 123154362794036)) (node (node (lf 53330676293657) (lf 8855337977568157040698) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167501956) (lf 1103512760522489876) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1974385) (lf 7231916398394055458848) (lf 1974385) (lf 1974385)) (lf 1117015860944044043))) (node (node (node (lf 9731907717) (lf 8486511163792654336024) (lf 9731907717) (lf 9731907717)) (node (lf 102816082665643) (lf 9150566955237920948296) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079569) (lf 1130511270018580522) (lf 16175079569) (lf 16175079569)) (lf 3293443)) (node (node (lf 10134659219) (lf 1117012562409111580) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 1035947769519194202) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305051) (lf 138002266128458) (lf 15101305051) (lf 15101305051)) (lf 3342667)) (node (node (lf 50031738724379) (lf 109959619084340) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115221553312) (lf 137997836943368) (lf 106115221553312) (lf 106115221553312)) (node (lf 15973802210) (lf 8191020978444014092300) (lf 15973802210) (lf 15973802210)) (lf 918839882200645643)) (node (node (lf 1335331) (lf 8855419042361449857082) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 137998776467478) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 91265371258918) (lf 679987) (lf 679987)) (lf 136347495776267)))) (node (node (node (node (lf 1106053) (lf 8486276976612030644248) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8412616123096857378880) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 138001058627616) (lf 1679437) (lf 1679437)) (node (lf 66528440295513) (lf 107759119417412) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 918828891648401540) (lf 954857684640038940) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 1117002667207360584) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 138000521297968) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 83572884127876) (lf 7379535393577343860780) (lf 83572884127876) (lf 83572884127876)) (node (lf 12349489318) (lf 1117018059967381604) (lf 12349489318) (lf 12349489318)) (node (lf 1843297) (lf 6493929528659879837704) (lf 1843297) (lf 1843297)) (lf 1026904286984699928)) (node (node (lf 15944663597068) (lf 125351439925300) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412161093) (lf 1103492968776024076) (lf 46734412161093) (lf 46734412161093)) (node (lf 60480320978986) (lf 6051252713483388846100) (lf 60480320978986) (lf 60480320978986)) (lf 1026932871938015243))) (node (node (node (lf 1409392645) (lf 8486340027006813945880) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 8486529200181396406336) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1103489671851704356) (lf 1695823) (lf 1695823)) (lf 2105581)) (node (node (lf 1695879) (lf 1026922976333217820) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 8855419056655101018196) (lf 7449600047) (lf 7449600047)) (node (lf 14899888278) (lf 138001863180350) (lf 14899888278) (lf 14899888278)) (lf 3211559)) (node (node (lf 1302679) (lf 9150593961442522431532) (lf 1302679) (lf 1302679)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 101164197281800) (lf 7181492323) (lf 7181492323)) (lf 7113768971)) (node (node (lf 10671579287) (lf 8043645209526441345082) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 1130500273425743892) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324303) (lf 82469278236694) (lf 69826438324303) (lf 69826438324303)) (lf 1035947770123173978))) (node (node (node (lf 188423) (lf 8265096191712208519192) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 8486421118188385828936) (lf 96768164659336) (lf 96768164659336)) (node (lf 15101190345) (lf 1130514568285077542) (lf 15101190345) (lf 15101190345)) (lf 17249018049)) (node (node (lf 10805715081) (lf 109959619084316) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 1035944470984310868) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154083866) (lf 1130534361507938372) (lf 51683154083866) (lf 51683154083866)) (lf 3350935)) (node (node (lf 101715094462601) (lf 1116994970222805044) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705567) (lf 134699301715976) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099008066820260036) (lf 5682263784414951669772) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 136347495333895)) (node (node (lf 87046201075363972919820304) (lf 918836585679126586) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736542807803314182) (lf 1130494776001740822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584202800) (lf 909828290536620064) (lf 7584202800) (lf 7584202800)) (lf 1080989263955099748))) (node (node (node (lf 13490135177) (lf 8486529178191163850776) (lf 13490135177) (lf 13490135177)) (node (lf 95669055742114) (lf 9150593976835685220424) (lf 95669055742114) (lf 95669055742114)) (node (lf 1080987069697327248) (lf 1130525563669954602) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3178761)) (node (node (lf 10403111059) (lf 1117015860944044060) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 9150666044325327929434) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 134706147213400) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 1008922871206674484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027619828400288) (lf 1130484879725854732) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 130857387704486) (lf 6051225687487578062860) (lf 130857387704486) (lf 130857387704486)) (lf 1035933476472012864)) (node (node (lf 2886000675) (lf 8486511182484352008250) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130494776270176282) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1071957877793341482) (lf 2007251) (lf 2007251)) (lf 136348502573176))))) (node (node (node (node (node (lf 90117) (lf 954846689523630104) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 9150611983537613340730) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1130511268944838682) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 1071964475802632260) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 8855473066865280729112) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 9150611991234194735176) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 138001058758704) (lf 5704933395) (lf 5704933395)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 126450951569436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 9150612004428334268512) (lf 1466515) (lf 1466515)) (node (lf 69825364451407) (lf 134706147213416) (lf 69825364451407) (lf 69825364451407)) (lf 3187075)) (node (node (lf 102265185853586) (lf 1117009263874179124) (lf 102265185853586) (lf 102265185853586)) (node (lf 5570617411) (lf 1130493675819008012) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243913) (lf 738667309400621068) (lf 62129454243913) (lf 62129454243913)) (lf 1080969471201902603))) (node (node (node (lf 1335431) (lf 954846689523826712) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 8265096213702441074752) (lf 11611185285) (lf 11611185285)) (node (lf 5167939596) (lf 1130514567882424352) (lf 5167939596) (lf 5167939596)) (node (lf 17181909236) (lf 122052099637318) (lf 17181909236) (lf 17181909236))) (node (node (lf 647185) (lf 119852807651356) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 9150566957436944203852) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330671253) (lf 16443179078) (lf 121510330671253) (lf 121510330671253)) (lf 3293463)) (node (node (lf 116558434312324) (lf 864785693569187884) (lf 116558434312324) (lf 116558434312324)) (node (lf 1581241) (lf 1080990361923174502) (lf 1581241) (lf 1581241)) (node (lf 6510280736) (lf 5903651732698609958920) (lf 6510280736) (lf 6510280736)) (lf 1116976279532273688)) (node (node (lf 4228128799) (lf 1080990361923141684) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1103512759985618956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177901) (lf 999900282278887444) (lf 16175177901) (lf 16175177901)) (lf 1117004865827602443))) (node (node (node (lf 10000343173) (lf 8486367048604578218008) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 1035933474525855808) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 1130525563267301412) (lf 7449731143) (lf 7449731143)) (lf 1153058959936815324)) (node (node (lf 1187857) (lf 981890277923356700) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1008922871877861460) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 138003608223806) (lf 48933972287513) (lf 48933972287513)) (lf 3195179)) (node (node (lf 18143619768329) (lf 9150620983040286703660) (lf 18143619768329) (lf 18143619768329)) (node (lf 32438948806682) (lf 1130488177992351752) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789603) (lf 74772696776712) (lf 15369789603) (lf 15369789603)) (lf 1008900880973791243)) (node (node (lf 35736342749213) (lf 8855301948771138011194) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311429) (lf 1103489670777962516) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192058031) (lf 792718202718519322) (lf 132507192058031) (lf 132507192058031)) (lf 119855223881739))) (node (node (node (lf 1368199) (lf 954846692342661144) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 8486457146985404858440) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758963857) (lf 1103512761730449446) (lf 13758963857) (lf 13758963857)) (lf 3162371)) (node (node (lf 1450129) (lf 1008922871206674460) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 1117009264277127252) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 16442523718) (lf 122610245066907) (lf 122610245066907)) (lf 3211591)) (node (node (lf 828750302635278484) (lf 954873077803057204) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738356162593) (lf 137997836664840) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 981886982408585274)) (node (node (lf 123708011454617) (lf 8486457139288823463994) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259987013) (lf 1103489670912180246) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248952497) (lf 87967910117408) (lf 17248952497) (lf 17248952497)) (lf 126450951569419)))) (node (node (node (node (lf 155659) (lf 1116976278524887064) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1035930177333149754) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1130525562596212762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 130854232637544) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 1116976278525526040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299309604) (lf 9150620998433449492552) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916691) (lf 138000521019440) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 46731190542357) (lf 136347495776284) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557179428) (lf 1035951068054077536) (lf 3557179428) (lf 3557179428)) (node (lf 12913288357382577569822) (lf 5903588682303826657288) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 83571943833624)) (node (node (lf 981886983952621714) (lf 119855223881780) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14161584323) (lf 1130500272888872972) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 101164465504268) (lf 66527500738633) (lf 66527500738633)) (lf 105561572507659))) (node (node (node (lf 1597603) (lf 83569997676568) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 981890278997311552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1130534359092019232) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200461496) (lf 111057654448202) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 81605370723245044590002182) (lf 136347495333916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 9150611993433217990732) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 16443179096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277083)) (node (node (lf 1252017190694215686) (lf 9150503889449974857772) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16711622809) (lf 1080990362862747750) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 828750301493461000) (lf 141302345490593) (lf 141302345490593)) (lf 105557411463179)) (node (node (lf 6375596059) (lf 136347495776308) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 1130491477332590612) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 81370840350740) (lf 1957999) (lf 1957999)) (lf 1035944469373550603))) (node (node (node (lf 11074117765) (lf 8412616101106624823320) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 1080969471202246720) (lf 12416508041) (lf 12416508041)) (node (lf 1958095) (lf 1130496976098770982) (lf 1958095) (lf 1958095)) (lf 69826438225983)) (node (node (lf 2214731785) (lf 105561572507676) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 8486529211176512684116) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 138004682096702) (lf 66526963769369) (lf 66526963769369)) (lf 3211569)) (node (node (lf 48930482233365) (lf 9150666019036560490540) (lf 48930482233365) (lf 48930482233365)) (node (lf 137451504222362) (lf 1103473177297993736) (lf 137451504222362) (lf 137451504222362)) (node (lf 1876069) (lf 74772696842248) (lf 1876069) (lf 1876069)) (lf 105557411659787)) (node (node (lf 35736342732817) (lf 8043681238323460374586) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412634141899923931268) (lf 1130525562193559572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131957436039342) (lf 828752502127362080) (lf 131957436039342) (lf 131957436039342)) (lf 1080987063388209163))) (node (node (node (lf 9740205138888510980100) (lf 9150566928849641881624) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 8412697192288196706376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079625) (lf 138001058709546) (lf 16175079625) (lf 16175079625)) (lf 3227907)) (node (node (lf 1812127763) (lf 116556688949276) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 1035947768177016922) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029609626) (lf 138002265997386) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342663)) (node (node (lf 1269787) (lf 109958276907060) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 137997836812296) (lf 106115288670369) (lf 106115288670369)) (node (lf 56631493189671) (lf 666609715362562060) (lf 56631493189671) (lf 56631493189671)) (lf 1116994971229945914)) (node (node (lf 1008911880453079184) (lf 8412697184591615311930) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 1130514567211335702) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 765702101304426532) (lf 974899) (lf 974899)) (lf 126452293746699)))) (node (node (node (node (lf 548883) (lf 7822194189957278826520) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 9150666026733141884986) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 1130494776672829472) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121147495) (lf 6979895358) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 94561490010140) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 109959619362888) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 138000521166896) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 83418980732527781374738436) (lf 94565113954348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606359) (lf 8855473108646722584676) (lf 12416606359) (lf 12416606359)) (node (lf 14967070927) (lf 666607516339306504) (lf 14967070927) (lf 14967070927)) (lf 954846692946640920)) (node (node (lf 18143888187405) (lf 1117015860944044084) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1130511268005314572) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 76972793839628) (lf 61030076604459) (lf 61030076604459)) (lf 1035937872303685643))) (node (node (node (lf 1409359877) (lf 7822257240352062128152) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368627269638) (lf 8412724209487914467392) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13758931085) (lf 1130500274499485732) (lf 13758931085) (lf 13758931085)) (lf 2056429)) (node (node (lf 1695889) (lf 954865381221548060) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 9150666036628746534988) (lf 7449468971) (lf 7449468971)) (node (lf 14899888278) (lf 134706147819630) (lf 14899888278) (lf 14899888278)) (lf 3178789)) (node (node (lf 10671562903) (lf 8486484153190006341676) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 136347898544234) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 792708307113869320) (lf 1859683) (lf 1859683)) (lf 123151744991243)) (node (node (lf 10805829787) (lf 136347898544180) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 1130494775867523092) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826572574823) (lf 792716003695263766) (lf 69826572574823) (lf 69826572574823)) (lf 116556688949259))) (node (node (node (lf 13221798021) (lf 900803496814116888) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 1080969472141819968) (lf 12416589961) (lf 12416589961)) (node (lf 13893214409) (lf 1130511269750145062) (lf 13893214409) (lf 13893214409)) (lf 69826371108926)) (node (node (lf 10805715085) (lf 1035937872303685660) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 1035944469642133588) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909840411) (lf 1130525565414785092) (lf 52232909840411) (lf 52232909840411)) (lf 3244351)) (node (node (lf 84122774184073) (lf 1008908577555300404) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956079) (lf 1130500272620437512) (lf 69823350956079) (lf 69823350956079)) (node (lf 55531914428452) (lf 74773770731528) (lf 55531914428452) (lf 55531914428452)) (lf 125351036878859)) (node (node (lf 53330676293649) (lf 9150485882748046737466) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 1130534358286712852) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856913457) (lf 101165807681568) (lf 62129856913457) (lf 62129856913457)) (lf 123153758814219))) (node (node (node (lf 10268778629) (lf 8855446045267516456984) (lf 10268778629) (lf 10268778629)) (node (lf 102815948431523) (lf 8412724213885960978504) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069697327304) (lf 138000118366250) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3318163)) (node (node (lf 10403094675) (lf 119855223881756) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 1080983764853407834) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853205) (lf 1130534361910591562) (lf 14832853205) (lf 14832853205)) (lf 3227993)) (node (node (lf 50031738740763) (lf 112157300195380) (lf 50031738740763) (lf 50031738740763)) (node (lf 140750441873584) (lf 1103512759717183496) (lf 140750441873584) (lf 140750441873584)) (node (lf 130857387704486) (lf 666609717644263436) (lf 130857387704486) (lf 130857387704486)) (lf 954868679756480523)) (node (node (lf 2617548835) (lf 9150566947541339553850) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 1130534358420930582) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 91266445000742) (lf 64877763379250) (lf 64877763379250)) (lf 8456585227)))) (node (node (node (node (lf 1204357) (lf 9150359763266782461976) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 8855337980866691924032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 137999447212064) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528373178456) (lf 1071964470836248644) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 112161729937549) (lf 981879282806915100) (lf 112161729937549) (lf 112161729937549)) (node (lf 792728653582860428) (lf 8486457149184428113996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48384216547396) (lf 1130534360165761072) (lf 48384216547396) (lf 48384216547396)) (lf 3162391)) (node (node (lf 954846693886673028) (lf 8043618180232095678508) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12349489302) (lf 125352782151780) (lf 12349489302) (lf 12349489302)) (node (lf 53332690018337) (lf 828744803935240200) (lf 53332690018337) (lf 53332690018337)) (lf 1035911486239457304)) (node (node (lf 17594132365324) (lf 1080989262411497524) (lf 17594132365324) (lf 17594132365324)) (node (lf 55530505183301) (lf 1130514566540247052) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320782378) (lf 7453223277486374420500) (lf 60480320782378) (lf 60480320782378)) (lf 1035940071326973963))) (node (node (node (lf 2483134469) (lf 8855274908481676066840) (lf 2483134469) (lf 2483134469)) (node (lf 1433767) (lf 1026926275271098432) (lf 1433767) (lf 1433767)) (node (lf 5302214727) (lf 134701180829732) (lf 5302214727) (lf 5302214727)) (lf 2105565)) (node (node (lf 1433759) (lf 1080966172666970140) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 9150566961834990714964) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 16442245182) (lf 53332287332425) (lf 53332287332425)) (lf 3227943)) (node (node (lf 1253401) (lf 1008900882987483180) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 1103463281693196296) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181459523) (lf 101164197412872) (lf 7181459523) (lf 7181459523)) (lf 131948911755275)) (node (node (lf 14966579355) (lf 8265006138411358617658) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 134702523645972) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324271) (lf 82470351978518) (lf 69826438324271) (lf 69826438324271)) (lf 1035947767908483083))) (node (node (node (lf 319495) (lf 8412670144302153367576) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 8855355999663247949896) (lf 101166211170440) (lf 101166211170440)) (node (lf 16174932169) (lf 134701315194918) (lf 16174932169) (lf 16174932169)) (lf 17248952545)) (node (node (lf 11879456905) (lf 954875276826345500) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1080980466318524500) (lf 12953460911) (lf 12953460911)) (node (lf 51683154018330) (lf 138002265882694) (lf 51683154018330) (lf 51683154018330)) (lf 3178821)) (node (node (lf 101715631349909) (lf 981890277923356724) (lf 101715631349909) (lf 101715631349909)) (node (lf 11732417495893935505438) (lf 137997836599304) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099008066820260004) (lf 5903624713299868942348) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 136348502523956)) (node (node (lf 87046201075363972919787536) (lf 9150503897146556252218) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106405347334) (lf 1130496975025029142) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7584153648) (lf 101165808025632) (lf 7584153648) (lf 7584153648)) (lf 1080989262411497483))) (node (node (node (lf 7379382255801213173892) (lf 8855464059666025971736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102266259734699) (lf 1008916276150272072) (lf 102266259734699) (lf 102266259734699)) (node (lf 1080987069697294480) (lf 134701583761450) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3211529)) (node (node (lf 12013723795) (lf 1035953265466703900) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1080983765792981082) (lf 3557187603) (lf 3557187603)) (node (lf 14832804045) (lf 138004682096728) (lf 14832804045) (lf 14832804045)) (lf 3342697)) (node (node (lf 85232590957989897477251082) (lf 1026937269984591924) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1130485979237498892) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 6051252709085342334988) (lf 62129454243941) (lf 62129454243941)) (lf 1035933474257109003)) (node (node (lf 3422904355) (lf 9150593969139103825978) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 1130496975293464602) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 1071957878195994672) (lf 2007219) (lf 2007219)) (lf 136347898544139))))) (node (node (node (node (node (lf 155653) (lf 981868287690506264) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1035930175990972474) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 137999044624410) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 12348751942) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 9150620972045170425880) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1026930674659786824) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 138000520953904) (lf 1745107) (lf 1745107)) (lf 3178765)) (node (node (lf 1220629) (lf 1080990361923141660) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1026943868799320160) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451359) (lf 138004682096744) (lf 69825364451359) (lf 69825364451359)) (lf 3219847)) (node (node (lf 119857371898002) (lf 116556688949300) (lf 119857371898002) (lf 119857371898002)) (node (lf 5570650179) (lf 1130494775330652172) (lf 5570650179) (lf 5570650179)) (node (lf 66527500755017) (lf 747674508655378444) (lf 66527500755017) (lf 66527500755017)) (lf 1116998269764829248))) (node (node (node (lf 1597575) (lf 1008889885857579032) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 9150539929242110165056) (lf 15369347237) (lf 15369347237)) (node (lf 13758980293) (lf 1130525562998865952) (lf 13758980293) (lf 13758980293)) (node (lf 140754200461496) (lf 6980042822) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 385055) (lf 125351036878876) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 9150593979034708475980) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 16845832262) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326231)) (node (node (lf 1237015) (lf 9150449846254446313516) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1117019159479009382) (lf 12953526425) (lf 12953526425)) (node (lf 15101321437) (lf 693629114103578632) (lf 15101321437) (lf 15101321437)) (lf 94560953008139)) (node (node (lf 6375612447) (lf 1117019159478976564) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943859833552900) (lf 1130534357749841932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676941) (lf 1071957876316946452) (lf 15906676941) (lf 15906676941)) (lf 112158642372619))) (node (node (node (lf 11074084997) (lf 9150449835259330035736) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 8855473088855513284672) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 134701181108260) (lf 7449862223) (lf 7449862223)) (lf 69826975227999)) (node (node (lf 1140957193) (lf 1026926274868150300) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8855446078252865290324) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 16442523710) (lf 66526426865689) (lf 66526426865689)) (lf 3244331)) (node (node (lf 48930482233367) (lf 1080958476085968940) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816351084699) (lf 1130491476527284232) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 882780298453483528) (lf 15504007363) (lf 15504007363)) (lf 94565113888779)) (node (node (lf 53330676293663) (lf 9150449853951027707962) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 134700107087892) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235982) (lf 101165405028378) (lf 131957436235982) (lf 131957436235982)) (lf 1035951068658057312))) (node (node (node (lf 1122313) (lf 8412697165899917639704) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 8855392028460266979400) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079629) (lf 1130534359494672422) (lf 16175079629) (lf 16175079629)) (lf 3187075)) (node (node (lf 1204243) (lf 1026937269984591900) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 9150593986731289870426) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 16845176902) (lf 122610245001371) (lf 122610245001371)) (lf 3227975)) (node (node (lf 828746454143238280) (lf 1008916274136809524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362584112) (lf 1103492968507588616) (lf 4362584112) (lf 4362584112)) (node (lf 61029942616135) (lf 828743704692031500) (lf 61029942616135) (lf 61029942616135)) (lf 102261695397895)) (node (node (lf 864779649745617040) (lf 8855392020763685584954) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 40136939708425) (lf 1130511268676403222) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837104) (lf 1071944679626948640) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1117019160485757030)))) (node (node (node (node (lf 286731) (lf 83571339657240) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1080966172667363386) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 137999044902938) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 107756837699646) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 9150666008041444212760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309580) (lf 1035937873914544200) (lf 26391299309580) (lf 26391299309580)) (node (lf 1794259) (lf 1103492971191943216) (lf 1794259) (lf 1794259)) (lf 3211535)) (node (node (lf 46732801155093) (lf 1117024657037197340) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557179412) (lf 1117015860944126048) (lf 3557179412) (lf 3557179412)) (node (lf 15101321435) (lf 828739306377019400) (lf 15101321435) (lf 15101321435)) (lf 864774695634010123)) (node (node (lf 18143888236565) (lf 1026943867054456884) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 134702523580428) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642313) (lf 1071957875780075532) (lf 66528037642313) (lf 66528037642313)) (lf 954873081225707592))) (node (node (node (lf 873787397950718084) (lf 1080947480969248792) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 8855419045659984740416) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 1130494776941264932) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 122052770775128) (lf 2056411) (lf 2056411))) (node (node (lf 1187975) (lf 8456142876) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8855473095452583051340) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653250196) (lf 138003608961118) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178785)) (node (node (lf 1252017190627065862) (lf 8265096202707324796972) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526425) (lf 1117019159881777254) (lf 12953526425) (lf 12953526425)) (node (lf 15101304993) (lf 720650711867850760) (lf 15101304993) (lf 15101304993)) (lf 112155286536203)) (node (node (lf 4228112407) (lf 8456585268) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1103472078591655956) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 909808494495481876) (lf 62129856929895) (lf 62129856929895)) (lf 1080980467862077524))) (node (node (node (lf 13221601413) (lf 8486403077401597247512) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 1116998268758081600) (lf 12416589989) (lf 12416589989)) (node (lf 14966972619) (lf 1130500274633703462) (lf 14966972619) (lf 14966972619)) (lf 69826908110942)) (node (node (lf 3288473609) (lf 954873077803057180) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 8855464092651374805076) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426767385) (lf 134703328313412) (lf 66526426767385) (lf 66526426767385)) (lf 3244337)) (node (node (lf 48929945329673) (lf 1116987274044571692) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126002723126591642) (lf 1130494775062216712) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 74773770584072) (lf 57731139018789) (lf 57731139018789)) (lf 112155286732811)) (node (node (lf 53330676293661) (lf 8265042167208377647162) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 134700107366420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080995317645164718) (lf 747685504979615776) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1117015860944044039))) (node (node (node (lf 9740205143286557491204) (lf 981868290106933272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 8486484168583169130568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101141137) (lf 134701583417386) (lf 15101141137) (lf 15101141137)) (lf 3252619)) (node (node (lf 3422773267) (lf 1008926169741606940) (lf 3422773267) (lf 3422773267)) (node (lf 16174817457) (lf 8855473103149164445786) (lf 16174817457) (lf 16174817457)) (node (lf 9224362949183415074970) (lf 1130525565817438282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195211)) (node (node (lf 32437539397651) (lf 1080973869248479284) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197695649) (lf 1130525561388253192) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231)) (lf 102263642112058)) (node (node (lf 8265006124671624741008) (lf 8486484160886587736122) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57730333745221) (lf 1130525562327777302) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 792723699068698660) (lf 811091) (lf 811091)) (lf 131948912394251)))) (node (node (node (node (lf 548899) (lf 8264916047727113371672) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 1080966173606936634) (lf 29140078338083) (lf 29140078338083)) (node (lf 119860459299010) (lf 1130496975696117792) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523800679) (lf 909834881834991684) (lf 8523800679) (lf 8523800679))) (node (node (lf 94567664820356) (lf 837764092583575580) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390292621) (lf 9150666034429723279432) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1130525564072607792) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 117108257235091) (lf 1116987273641361452) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416508055) (lf 9150621013826612281444) (lf 12416508055) (lf 12416508055)) (node (lf 14967070879) (lf 666607517547266056) (lf 14967070879) (lf 14967070879)) (lf 981868290710913048)) (node (node (lf 17594132414484) (lf 123153758814260) (lf 17594132414484) (lf 17594132414484)) (node (lf 46734143692867) (lf 134699570216972) (lf 46734143692867) (lf 46734143692867)) (node (lf 58830516477995) (lf 1071933684510670860) (lf 58830516477995) (lf 58830516477995)) (lf 1080973870792310856))) (node (node (node (lf 2483101701) (lf 8264979098121896673304) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 8486511185782886891584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738445) (lf 138001058660388) (lf 14832738445) (lf 14832738445)) (lf 2056413)) (node (node (lf 1302663) (lf 981886979388424220) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1117004866230616140) (lf 4228243495) (lf 4228243495)) (node (lf 1720470) (lf 138004682702958) (lf 1720470) (lf 1720470)) (lf 3195173)) (node (node (lf 1253527) (lf 9150566939844758159404) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 1117024657439916144) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 882806691161735176) (lf 6913040483) (lf 6913040483)) (lf 125353386082332)) (node (node (lf 10805829783) (lf 7379562422871689527354) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 1130496974890811412) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826572574799) (lf 101165136805910) (lf 69826572574799) (lf 69826572574799)) (lf 1008926172358901850))) (node (node (node (lf 1105927) (lf 8855355973274968883224) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 1116998269160849472) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15101190349) (lf 134701315047462) (lf 15101190349) (lf 15101190349)) (lf 17249018097)) (node (node (lf 11879456909) (lf 1080973869248479260) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 8855473099850629562452) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 50033349713947) (lf 134703328591940) (lf 50033349713947) (lf 50033349713947)) (lf 3277119)) (node (node (lf 101715094462613) (lf 1026922976333217844) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956063) (lf 134702523547656) (lf 69823350956063) (lf 69823350956063)) (node (lf 130307497681093) (lf 1071931485487562760) (lf 130307497681093) (lf 130307497681093)) (lf 9060565044)) (node (node (lf 87045020344130017658339344) (lf 900822188511789114) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027628456416746422278) (lf 1130488178931875862) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584202856) (lf 882806692772347936) (lf 7584202856) (lf 7584202856)) (lf 1035953265466703883))) (node (node (node (lf 13490004101) (lf 9150593950447406153752) (lf 13490004101) (lf 13490004101)) (node (lf 102816082649251) (lf 8486511190180933402696) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008919579920498832) (lf 1130514568553513002) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3326211)) (node (node (lf 12013707411) (lf 1026943867054456860) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1117012562409242714) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 16442523736) (lf 14832853197) (lf 14832853197)) (lf 3277151)) (node (node (lf 50031738707987) (lf 1117004865827602484) (lf 50031738707987) (lf 50031738707987)) (node (lf 140750441873568) (lf 1130534357481406472) (lf 140750441873568) (lf 140750441873568)) (node (lf 15503999142) (lf 8781316788803793485836) (lf 15503999142) (lf 15503999142)) (lf 981890277923356679)) (node (node (lf 2885984291) (lf 981886981804605498) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 1130491477735243802) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 91266445148198) (lf 2056437) (lf 2056437)) (lf 1117024658043895920)))) (node (node (node (node (lf 1335429) (lf 774702707247513624) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 9150485886046581620800) (lf 11611185315) (lf 11611185315)) (node (lf 5167988804) (lf 1103489671583268896) (lf 5167988804) (lf 5167988804)) (node (lf 8121139304) (lf 999906875724726340) (lf 8121139304) (lf 8121139304))) (node (node (lf 112161729912964) (lf 1080958476085461020) (lf 112161729912964) (lf 112161729912964)) (node (lf 1062946280693907620) (lf 8855392030659290234956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48384216547348) (lf 16443179070) (lf 48384216547348) (lf 48384216547348)) (lf 3211543)) (node (node (lf 116558434312338) (lf 837764095804915756) (lf 116558434312338) (lf 116558434312338)) (node (lf 101167016493206) (lf 9150666049822886068324) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510329944) (lf 675614715594063880) (lf 6510329944) (lf 6510329944)) (lf 1035911484024225803)) (node (node (lf 1302559) (lf 1117018059967332404) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1130525561656688652) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830449360938) (lf 7453250299084138692628) (lf 58830449360938) (lf 58830449360938)) (lf 112157300195339))) (node (node (node (lf 4630683653) (lf 9150422813661565763608) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 8855464081656258527296) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 137999715713060) (lf 6375989323) (lf 6375989323)) (lf 2007277)) (node (node (lf 1695903) (lf 1116994970222805020) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 981901275455766612) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 16844898366) (lf 66526963769429) (lf 66526963769429)) (lf 3260711)) (node (node (lf 18143619768341) (lf 1026915280154820652) (lf 18143619768341) (lf 18143619768341)) (node (lf 34088820293674) (lf 1130484879457419272) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181459491) (lf 1071957875511640072) (lf 7181459491) (lf 7181459491)) (lf 136347495137291)) (node (node (lf 14966579351) (lf 8412580091001303466042) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 138001058529300) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291535) (lf 82470352125974) (lf 69826438291535) (lf 69826438291535)) (lf 1117012562409111559))) (node (node (node (lf 581639) (lf 8486457120597125791768) (lf 581639) (lf 581639)) (node (lf 101166882275464) (lf 9150503904843137646664) (lf 101166882275464) (lf 101166882275464)) (node (lf 16175079631) (lf 137999850078246) (lf 16175079631) (lf 16175079631)) (lf 17248952513)) (node (node (lf 1187977) (lf 112157300195356) (lf 1187977) (lf 1187977)) (node (lf 16174686383) (lf 1117009263874359380) (lf 16174686383) (lf 16174686383)) (node (lf 50033282596890) (lf 16442392646) (lf 50033282596890) (lf 50033282596890)) (lf 3195205)) (node (node (lf 101715094446217) (lf 1026926274868150324) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251527134608856825886) (lf 1103489669972656136) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1099004218327990436) (lf 6051198665889813790732) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 136347495333899)) (node (node (lf 106113677910169) (lf 8043735281518988918842) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736546106338197510) (lf 1130500273559961622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17248952559) (lf 87966836310048) (lf 17248952559) (lf 17248952559)) (lf 1117018060974129252))) (node (node (node (lf 106507) (lf 9150611964845915668504) (lf 106507) (lf 106507)) (node (lf 102266125508770) (lf 8486529204579442917448) (lf 102266125508770) (lf 102266125508770)) (node (lf 1080987069563076752) (lf 138000118644778) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3227913)) (node (node (lf 14161207443) (lf 1080989262411497500) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 1117012562812010586) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 134705073422430) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 1035944469373550644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1130488178260787212) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 828750301761896460) (lf 66527500755045) (lf 66527500755045)) (lf 105560230330379)) (node (node (lf 6644129827) (lf 8486529196882861523002) (lf 6644129827) (lf 6644129827)) (node (lf 58829174317131) (lf 1130500273828397082) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056419) (lf 96762929397808) (lf 2056419) (lf 2056419)) (lf 774702701744455704))))) (node (node (node (node (node (lf 286725) (lf 1026904284635299864) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8855473085556978401338) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1130514567479771162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 12348883014) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 1035911485635477528) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1035937872572366920) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 1130511270421233712) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 29139004465171) (lf 1117019159478976540) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 8855473106447699329120) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 5460866824533992112136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 83571943604235)) (node (node (lf 119859250970779) (lf 119853881704500) (lf 119859250970779) (lf 119859250970779)) (node (lf 6644392003) (lf 1130496974353940492) (lf 6644392003) (lf 6644392003)) (node (lf 66528037642341) (lf 765688907164893196) (lf 66528037642341) (lf 66528037642341)) (lf 1116998268757737483))) (node (node (node (lf 1335443) (lf 1026904284635496472) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 8265123235300205346880) (lf 15369281669) (lf 15369281669)) (node (lf 14832738507) (lf 134700912672800) (lf 14832738507) (lf 14832738507)) (node (lf 140754200461496) (lf 122052770775110) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 647199) (lf 126450682724380) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 8486529206778466173004) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364884) (lf 134703731900490) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195163)) (node (node (lf 10256524826167014998022) (lf 7822320301741961707564) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1515673) (lf 126452293779558) (lf 1515673) (lf 1515673)) (node (lf 17248821471) (lf 6051252706886319079432) (lf 17248821471) (lf 17248821471)) (lf 9060122652)) (node (node (lf 2080595991) (lf 126452293746740) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 1130485979774369812) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676909) (lf 81369766543380) (lf 15906676909) (lf 15906676909)) (lf 1008922873824018516))) (node (node (node (lf 13221568645) (lf 7822320290746845429784) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 9150620994035402981440) (lf 12416589991) (lf 12416589991)) (node (lf 1695947) (lf 1103512761596231716) (lf 1695947) (lf 1695947)) (lf 69826975227967)) (node (node (lf 2214731789) (lf 105560230330396) (lf 2214731789) (lf 2214731789)) (node (lf 1071953480082866342) (lf 9150593983432754987092) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526963769417) (lf 16845176894) (lf 66526963769417) (lf 66526963769417)) (lf 3309867)) (node (node (lf 48929945346057) (lf 1116987273641803820) (lf 48929945346057) (lf 48929945346057)) (node (lf 137451504287914) (lf 1103472077786349576) (lf 137451504287914) (lf 137451504287914)) (node (lf 15504007331) (lf 882780299661443080) (lf 15504007331) (lf 15504007331)) (lf 1116987274648551468)) (node (node (lf 35736342732825) (lf 864793391492759610) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172896167502018) (lf 137998641971220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131957436235950) (lf 882790194058133530) (lf 131957436235950) (lf 131957436235950)) (lf 1035951066443415563))) (node (node (node (lf 9739988966106397196292) (lf 8486484142194890063896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 9150539933640156676168) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101173905) (lf 1130500274902138922) (lf 15101173905) (lf 15101173905)) (lf 3195139)) (node (node (lf 1543675923) (lf 1035944469373550620) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 9150612001129799385178) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675210) (lf 134706147213382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260743)) (node (node (lf 828750302635278472) (lf 1026930672914726964) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362584096) (lf 1130514566271811592) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616103) (lf 666609714825691148) (lf 61029942616103) (lf 61029942616103)) (lf 102261695397899)) (node (node (lf 1008894837821472912) (lf 9150539925943575281722) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745223) (lf 134700241305622) (lf 57730333745223) (lf 57730333745223)) (node (lf 974947) (lf 87967910264864) (lf 974947) (lf 974947)) (lf 1117019159478976523)))) (node (node (node (node (lf 548875) (lf 774702702281457688) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1116994970223198266) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300482) (lf 1130534358689366042) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007253) (lf 107758045659198) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017453136398098442) (lf 1080947481909264408) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741830492172) (lf 1080973869248757832) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728707) (lf 1130514568956166192) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 29139004465157) (lf 136347898544156) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140413874196) (lf 9150666047623862812768) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101321423) (lf 630578719320277000) (lf 15101321423) (lf 15101321423)) (lf 900803497418096664)) (node (node (lf 18143888236557) (lf 1035951066443415604) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 138001058463756) (lf 15235375299) (lf 15235375299)) (node (lf 13282160193960349040712) (lf 882782497476739084) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1008916276754251848))) (node (node (node (lf 1089541) (lf 1116976278525083672) (lf 1089541) (lf 1089541)) (node (lf 1324083581831888902) (lf 9150566950839874437184) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14832738501) (lf 1130496975964553252) (lf 14832738501) (lf 14832738501)) (node (lf 2056379) (lf 130849266532440) (lf 2056379) (lf 2056379))) (node (node (lf 1302673) (lf 864793387331960860) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 9150621000632472748108) (lf 3154468903) (lf 3154468903)) (node (lf 14967005335) (lf 16443179112) (lf 14967005335) (lf 14967005335)) (lf 3244321)) (node (node (lf 10268893331) (lf 9150539918246993887276) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 1117024657037197418) (lf 16711688377) (lf 16711688377)) (node (lf 17248821409) (lf 720650713075810312) (lf 17248821409) (lf 17248821409)) (lf 116557292929052)) (node (node (lf 6375596055) (lf 1117024657037197364) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1130493676355878932) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574827) (lf 81370840498196) (lf 69826572574827) (lf 69826572574827)) (lf 1117009264881107028))) (node (node (node (lf 11074183301) (lf 8855337958876459368472) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 105561572851776) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 134701314981926) (lf 16040714443) (lf 16040714443)) (lf 69826908110910)) (node (node (lf 3288604689) (lf 981894675969933340) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 9150611997831264501844) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900407449987383320) (lf 138001863196740) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260721)) (node (node (lf 48930482233353) (lf 954865381221548084) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244511) (lf 1130496974085505032) (lf 35738356244511) (lf 35738356244511)) (node (lf 57181383442500) (lf 909801897425715208) (lf 57181383442500) (lf 57181383442500)) (lf 116557292929076)) (node (node (lf 35736342700049) (lf 8412616119798322495546) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172895966150788) (lf 137998642249748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407076245678) (lf 765699903489130528) (lf 131407076245678) (lf 131407076245678)) (lf 1117015861950873696))) (node (node (node (lf 9740205143287027277830) (lf 8412724187497681911832) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 8855419050058031251528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174882961) (lf 138000118300714) (lf 16174882961) (lf 16174882961)) (lf 3260675)) (node (node (lf 5570256915) (lf 1080983764853276700) (lf 5570256915) (lf 5570256915)) (node (lf 16174686353) (lf 9150621008329054142554) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956382669815962) (lf 134703731245130) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293515)) (node (node (lf 50029725442067) (lf 1117002666804314164) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197630113) (lf 134699302060040) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 666609716570521612) (lf 131407143526567) (lf 131407143526567)) (lf 900825487650652224)) (node (node (lf 1008911880453030032) (lf 981886980462428218) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933166948361) (lf 134700241584150) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 882796791127900198) (lf 811059) (lf 811059)) (lf 136347495776263)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412490000317058220056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1116994970625966138) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860593516738) (lf 1130500274231050272) (lf 119860593516738) (lf 119860593516738)) (node (lf 2039929) (lf 107758045675588) (lf 2039929) (lf 2039929))) (node (node (lf 112159850864772) (lf 900814488306286620) (lf 112159850864772) (lf 112159850864772)) (node (lf 95119232770189) (lf 1080973870188331080) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 134701986414640) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 117108257235077) (lf 7084387488397454164012) (lf 117108257235077) (lf 117108257235077)) (node (lf 12013854871) (lf 1035953267077333092) (lf 12013854871) (lf 12013854871)) (node (lf 1008928926708908190) (lf 666607518621007880) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1008889888475185176)) (node (node (lf 17594132414476) (lf 1035953265466703924) (lf 17594132414476) (lf 17594132414476)) (node (lf 46734412128323) (lf 137998105100300) (lf 46734412128323) (lf 46734412128323)) (node (lf 60480320979018) (lf 6051225691885624573972) (lf 60480320979018) (lf 60480320979018)) (lf 1117002667811340360))) (node (node (node (lf 4630585349) (lf 8412553050711841521688) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 9150593972437638709312) (lf 1368227) (lf 1368227)) (node (lf 8707854107422429315212) (lf 137999715647524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105589)) (node (node (lf 1433735) (lf 1008908577555300380) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8486484175180238897236) (lf 7449468967) (lf 7449468967)) (node (lf 1818774) (lf 134703328297022) (lf 1818774) (lf 1818774)) (lf 3162407)) (node (node (lf 1237139) (lf 981879285223211052) (lf 1237139) (lf 1237139)) (node (lf 34638576115739) (lf 1103458883646619656) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 101164197134344) (lf 7181475939) (lf 7181475939)) (lf 126450682527755)) (node (node (lf 14966595743) (lf 7527136375461634375738) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 1103478675661520916) (lf 112713432342661) (lf 112713432342661)) (node (lf 69826438324327) (lf 882787995034877974) (lf 69826438324327) (lf 69826438324327)) (lf 1008926169741606923))) (node (node (node (lf 73735) (lf 9150503878454858579992) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 8412634141893413404744) (lf 101166882275492) (lf 101166882275492)) (node (lf 16174932173) (lf 137999849930790) (lf 16174932173) (lf 16174932173)) (lf 17249018081)) (node (node (lf 1187981) (lf 1117002666804314140) (lf 1187981) (lf 1187981)) (node (lf 11879702701) (lf 9150621005030519259220) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083914) (lf 138001863475268) (lf 51683154083914) (lf 51683154083914)) (lf 3309887)) (node (node (lf 101715631349911) (lf 102261695397940) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705583) (lf 138001058430984) (lf 69823216705583) (lf 69823216705583)) (node (lf 125909316706469) (lf 5534689831825006821388) (lf 125909316706469) (lf 125909316706469)) (lf 7113965579)) (node (node (lf 87046200935750735069642768) (lf 8043699252721969889338) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 1130491477466808342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129789796400) (lf 101165807747104) (lf 62129789796400) (lf 62129789796400)) (lf 125351439925259))) (node (node (node (lf 10268844169) (lf 1008889887871205400) (lf 10268844169) (lf 10268844169)) (node (lf 837765199746654370) (lf 8855446071655795523656) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1080977173958426768) (lf 138000118513706) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3350935)) (node (node (lf 14161191059) (lf 1035951066443415580) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 119855224012890) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 16845176920) (lf 15101305045) (lf 15101305045)) (lf 3293535)) (node (node (lf 85231410240267290920763402) (lf 112158642372660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441808032) (lf 1103463281961631756) (lf 140750441808032) (lf 140750441808032)) (node (lf 15973802150) (lf 675616914617319436) (lf 15973802150) (lf 15973802150)) (lf 981890277923356683)) (node (node (lf 3422855203) (lf 8412724206189379584058) (lf 3422855203) (lf 3422855203)) (node (lf 13490487432) (lf 1130493676758532122) (lf 13490487432) (lf 13490487432)) (node (lf 2007267) (lf 792726997603581994) (lf 2007267) (lf 2007267)) (lf 1117024657037197323)))) (node (node (node (node (lf 1597573) (lf 837753097467363352) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 900825487046672448) (lf 15369281699) (lf 15369281699)) (node (lf 5167988748) (lf 1130511269347491872) (lf 5167988748) (lf 5167988748)) (node (lf 8121139288) (lf 107759119564868) (lf 8121139288) (lf 8121139288))) (node (node (lf 253969) (lf 1116987273641295900) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 9150539935839179931724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734747664404) (lf 16845832254) (lf 46734747664404) (lf 46734747664404)) (lf 3227927)) (node (node (lf 954846693886673028) (lf 9150422824656682041388) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12349390998) (lf 1080989263351119972) (lf 12349390998) (lf 12349390998)) (node (lf 53332622901280) (lf 675614716802023432) (lf 53332622901280) (lf 53332622901280)) (lf 1080947482513244184)) (node (node (lf 2214846491) (lf 125352782102580) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 134699570495500) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177957) (lf 7453277320681902964756) (lf 16175177957) (lf 16175177957)) (lf 1080976068271767563))) (node (node (node (lf 4630814725) (lf 8043645190834743672856) (lf 4630814725) (lf 4630814725)) (node (lf 1892519) (lf 9150611986836148224064) (lf 1892519) (lf 1892519)) (node (lf 7449731147) (lf 1103492970386636836) (lf 7449731147) (lf 7449731147)) (lf 2007261)) (node (node (lf 1695919) (lf 102263037575196) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8412724220483030745172) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 138002265882686) (lf 53332287332377) (lf 53332287332377)) (lf 3309863)) (node (node (lf 13745439023113) (lf 9150611975841031946284) (lf 13745439023113) (lf 13745439023113)) (node (lf 34088820293658) (lf 1103464381204840456) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504023779) (lf 882780298319216648) (lf 15504023779) (lf 15504023779)) (lf 8455946251)) (node (node (lf 999887088878043286) (lf 8486367067296275890234) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377247941) (lf 134700107022356) (lf 125908377247941) (lf 125908377247941)) (node (lf 110621361578709332299202606) (lf 6051252716781923729434) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1117012562409111563))) (node (node (node (lf 1122439) (lf 8855392002071987912728) (lf 1122439) (lf 1122439)) (node (lf 101166882259080) (lf 8265096218100487585864) (lf 101166882259080) (lf 101166882259080)) (node (lf 15101173961) (lf 1130525563401519142) (lf 15101173961) (lf 15101173961)) (lf 17248821441)) (node (node (lf 11879587985) (lf 1117004865827602460) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 9150666041026793046100) (lf 132504104607919) (lf 132504104607919)) (node (lf 423388398255423514) (lf 16845045830) (lf 423388398255423514) (lf 423388398255423514)) (lf 3227973)) (node (node (lf 101715631349897) (lf 105560230330420) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732696719070832476190) (lf 1130511267736879112) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9003074083391570215076) (lf 6124985642184786214924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 8456142859)) (node (node (lf 123705863954585) (lf 8265096210403906191418) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 138001058545686) (lf 1646665) (lf 1646665)) (node (lf 16175194289) (lf 8781532972581023940640) (lf 16175194289) (lf 16175194289)) (lf 1117018059967332363))) (node (node (node (lf 221195) (lf 1026904286380720152) (lf 221195) (lf 221195)) (node (lf 102266259726498) (lf 1026930673317609544) (lf 102266259726498) (lf 102266259726498)) (node (lf 1728595) (lf 1130534359763107882) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 12013756563) (lf 1117018059967332380) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 8486529217773582450784) (lf 1532083) (lf 1532083)) (node (lf 69825498701915) (lf 138003608305758) (lf 69825498701915) (lf 69825498701915)) (lf 3309935)) (node (node (lf 120409073901723) (lf 116555346772020) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 1130491476795719692) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 7231844329804901122060) (lf 57731273498697) (lf 57731273498697)) (lf 1080969471201902599)) (node (node (lf 11208532131) (lf 1026922976736215098) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 138001058578458) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 96764003139632) (lf 2056403) (lf 2056403)) (lf 837753097467166744))))))
set_option maxRecDepth 524288 in
private def p29211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9478f8bfa9eaf0aac317824f0ece1d94140827b17f60a0c5fb824317f23c7e0fc8f1f04dd3d5664f8243048e30dc1418c848ddf3c9c65f42fd997e10fc6654263840209f2127c24f04c60d0c17e82f70dde3a447ab83510c02257c7a8c32306351bbe140862d0c5e2fec13e827b003a00ac1008207016202fc15282bb0586105c5fb8bf917fa303c603828900b608bc041843f16fa1afc04c86f908321bbc204837f0866300a131c28104c63d447ae83511ebe2ffc7aa8243049a2d0c5fc8c0d17fa015c0668e93050a1afc5be86f900961a0406b80990866300c1f8803700d53d7e5fb8bff0bea17f4319855b0646257c10c8a3a9ebb3d5c7af8bf70bea17f43198f5c9ebf2ffc140824d06460c9c5fe8a4f050a0b2c1b18b7d16622fd4069804b036a026423281ec9ebb26b410c855b16353d4674886011eae0d447a88f591eb7090c1904f599d22180418d4f519d22180418d8e911eae17d430085fd0c660c841918329047e29342ad8a430c223d4451d4f578bea18042fe863306360c841948243047e2ccc2ad8b270c262c6c7a8c57d0c39093e1a082631ea2093a7aac25304a22ff41418bf6849f0a045ad824f1e762e42127c287050a30dc1278c849ea330047a88c1b1ea706cc7534f519d222f8406581431ea13a460dc8e909ea33d4402b828100ce19e438186b71d2631447a98b91050e0a1461b824119093d4e316862f030e0624057801b01293d3e316862f1e9d3d46316862f00662f047a7c0f303113a160698e849e9b2fec2c98c069c87390c5a14f4b8c5a39027a4c0eb0cd93d1e0618f409e8b17f47a1c5750b9d3d0622580c09e7f3bb46258c73046615a463e4f3d88a2145a79dc0d11d852eae0578e8497532eac5d48b79031a2df25d4c193031e2ea25d5cbab17ea06445bf4f3984d63cbe0558ea90d853c6e7978f1b170d3cde31684131e4e1064018808a9e6b07e42b682349e67016c74982330ada31ca798c7010d753cbe1448285185d3cb6357867d8e0219f278cc05b1e313cae2218c568cdb01643364f2985ee0c2a793c62d082610a45cb4f25819e03345a24f23948629142d98a4e9e4309ac78fc6c30cd319a435c8e928cdb02ac347866d0d3e04b278ec6c30d960b4278dc28317053c6601980669e2f316478ac56d19b53c4e764808c8d0f1c143434e8d9d1a0b42788c69517093c3e5fc8f0d8ada3012785c0d71e13012c04a4f0781561a3c33686bb04653c1638286c29e07016c7734f018b5e2bc277fc19f031e02ac0458efd8d161c0c3424efb87d231da77cc0c905120b42761c04101293a763178a0b0b5e281234ac4471d3919de21f844319b519ce37580ab0cee1a52332c6b70d7e199433986790dd23b0a77bc66d1deb1a3c0554ef381561a2c34786650cda19e43728ec39d8601aa778c7010dc93bbe35f86f90dd13bb602d805d18ad3bae1188ee983e209fa773c1f904613b962248ed900b63a746478ee399163b862b68ede9d3b18b474e4edf87020f7276ec02704fd3b6e2b38c989db3110c6454ed78b260e04269840a9dab390460b4ed38ada0f6a768c43901c20302767c62d088a390463c4ecd80ce001409342d385a602aa765c089059e3b2634386cb8e0a1b2a763c44701813b16380869e948b294c52585b714890b4e34982d30da319cc3684ec380120f5a760c2ad1d1e016402e8be89d7f01fc0408bfa8d371c0c34d4baf831a02540248bae9d7b174c63e46ab8dfa1aaa75dc62f040e09fa75cc0ab0d1e19b435d8e929d373a6c0554eb78cda1aec1174e9f9d3e1ada75ac1a7024d3ace38186b69d631c143534eaf85463ab6100827e9d571c0c3704ea98e0a1a3274dce9b0d253a260558e890d593a9e317862d030d3a96055868f0cda1a7c09446a18d421bf435e4ea3824e019c750c69b1d3f1c0c33c4e9d8852104a74dc22f1d3319cc35f4e978a6e165a74ac6bf015619cc3494e918c5e18b47484e9383f208ba748c0f903153a3e1678e8d81563a2e3648e898e061a2a743c18d031e2f4c5d28e8580920252741c44119d13a0630a864e9cff18bc316818a9cfb184430e4e7b8bfe12d273cc5fd0ae539de2f2844b0b9d189e30783b309f61292105c60f0c4d0826104820b0c1139d609a831c9ce705c40ca4e718c221942737c46f0181188e30586550c4539b624084d89cd707341b34e698cb2182c19786269ccf182c3114e658c5e0d241a5830504f10bc617882df0181398e01380290a9111f6160827888e711cc059847c9cc318342ac86410949397e00d80290791397607a811882a30544556c0f102312a9e5538aa9955215ec2c38aae95532acc2be8aac954f2aac5548581154d18ae32b862a8003001c00082a904620b4472dc6b70e061b221a6c62f0699396637382058dfa1a82101c203040a182272bc44d082d395630184b29ca713fc2904e5189a239047214e4f815a07be05a81ea83d307bc05781e89c9b182c3134e4b8a52112423d4e49817607aa723c62f142114be297852d0c85391629385250c85390e5b384d316d9103e1c4840e9c8306dc2948e3f8892145a71ec05f01ba0fd403d440f884a111c2074e3b8802135a13bc20704ed38e6200859a9c6f13e432144df8a06137c21f864c88db100426e445988b211b406041018202061271ac489091600b2719c61f0bd60c2a718c2cb0515) (q (ReplayFast.packedGroup 6 0x105c20c837b07121a543228bf117ba2e5c0c78f3697e301fc6298b85006e063c0454bdd80ae3cd2322c0571826308460f83858ada3dc219dc07f088a0674316862f17ba32fc269859313de2bdc205833b0c8a0e125eec64b06720d7a5d3c62d0c5e2e9c60d4bd9870e06d47d28f81017618b431780cb019a03145fa8c1b184a30ac60b8b7f052a1a5460a8ba798460ce42c984d313dd0e1e7d28f831f02067405d805717aa2f645f6807f1f463da41c38bdb174e2fcc15b8bf117be03340628f6b17b92e9e7c18f8117aa3e945f680bd0c5e02ec1c38bdb17b209ec7b48fa300fe067402b85cf0b96158c5d38bdf05520b945ee4bdf9d2a08c21c3cf831f4a2fb47b48bd91f463e045ea807f033a02f405d8057055e0e1c5f985cf0b96158c11886bf0df21a4c0558ba7819a177c5ee43879f062f641578fa517da3da47c08bd50c5a2e9c5f584d30b262bdc3258be0870b0e141c385f2974f3e8c7c08bd500fe067405e80570c5a104c20b8be9083200a400f837b071215b45f2803707ca0f5c37086e30dca1c0c38287010db6199c34783a1002e02ac24b80e901962e9c5eb8bdf02b6046a7d2c1bd12892fc62b38bf09f4702ec31781f103f209fc5ed4fa1888630827cfc2b700ae0334055868b0d1e1c0c38086c90d760b5411885d10b5a158c7914e5b855202f405d85cf0b96158c2e882311cb60b527cec1b718353e6e35f86f90d4604b27cccc0b036e2fd27c7c0571f1d3e5e15a8ea29f2b19f436646a981d601fc3544767817618bc0f881f90ecd3e4e21980969f23015c0374f8f806a019a7c4c0311f113e360a180cb05523a8a7c5c5630b9d3e260c780889f0f31fc1498c489f0b173c64d4f83824a25127c0c1bb1d223dfe2ff84b89efb0ac41538c849ef734047bcc59319d93dde15c8c7e9eeb3aec2e88c731916308465e82b1019a3dce1b182d4985f3aec6358243185d32d6624824319693dc61f283d69d47015c76686f90d7e08bc00880071d453b3602b86810d463b327b7c4451d053db602b814302553dae14a8b7a9ed311045f446a982ee3d5c76286a89d53005c0558ea90ccd3d9e34982690d8f1be43634ead8c5e30cc7568c669ecb3d94607429384020a4a7b2c33918fd3d8e20b8c8e8dbf1c0436f4f618576312a375c6d90dd50a56317829504f53bf677e80aa9ebf319c19c8c84852718bc149827c9ebb19f43444f5781d6049a790c08104d13c7e51d80aa9e1317042fe85709dd30d441b24ed1857609fa75dc62f1ced075602b80cb034207540938e899d8a1aba14cc0d505323c2273bc207058209fa598c3e518052c9e36380170df219c258dce8903b128ee37e86909293177c2e5493d8902131424e434f8d2602aa127c2f7061908b6316862f049e24f41168e91069e32145f080591ea6306c06781a11d4e02ec05e81bb19862524637827f1d7600ac6288417055232fc041843d1d1a17442e589419282332a4a4c0cf01020a9c4a48ccb0b9617447468a2b888232f24a4c445129127fe20b8cbe92930a9c04080cf1d1a25062e98cc68ecf09fc637434f9d2218043198321063608ec75d824306460a743b3422d845a24f45fe8c010556093c300823b17f20c6402d8323069e09841618c0f12822fd40d18363019e1df4747844318092506607862d13fe25044a48a4e93ff303c3168e471293192c7208c0a92830d444d6892385ee0d0a3b3c62f123a25241a88922869f016c5fd8ebf03f23c82116c93d049e0d3c1168bf8869f3004318862f1d760d3c48e894906a216f4491434f8c660a741218bfe845b24f4318822d069e16f61918372869f2fe449e8bfd18020aac12786330c5e25042de8bf5069e24743b389ff17fe1aec19387010d8a09b45fd827f04020a8c06981e4869f16f45fa8941128a01845fc893d17fa3004127860106320c9c1a780c303c90d3e02d82ab14560d441a789ff0d7e1be43498ed10fe602aa4ffc05b0c5e27fa515c05b0c5e0b3c36687010d7627fe749822f1dd22fea2decbf900b624f45fe8c010556093c0d18363019e1df452782cf1d1e1b3421c87010d7608cc7a285bd181d25064a28941036a2fd24a2c601064125060ce8bf900b624f45fe8c010556093c316860106c6033c3be8a2b149e3a3c1908503037a302a49ec24f13fe17d430085fd0c663d5c600893d05ca25041a88b31128a0c64120823f181a156c593857b163525162fa85fd0c6609341948c0d0ab62ccc2c38b1a92833d5c49e82e105ae0b943008941047e0c6451d8c0c9283171c7918c0e927b3d5c60089ff0bea18042fe863312920d4449182ed0646251418c8241047e30342ad89410af624f251dc5fd0bea0934319855b1cee091c4918a3b05ca292c2bd8575148539de170832f05da251449e8587128d27fe300862f123a0b945068f1f0bea17f4319862f17fe09341948c0d0ab6283c2c389fe849f39dc12785f50bfa18cc3178f5717fe09345fb855b13fe08644ab4f578c023c7e748831b1d22180412383209cef093c2fa86010bfa18cc3178f1f1d223d6473b83210486255c619855b043227fa73bcf590c5e39dc19189c09cef3a4430086310c6618bc1658a0d064208fc11d8e769e3f2ffc5fe8c010c5e0a047ab80b11e3e2fdc141828917f62df413e801d01293c7e127862f0502090c1318bf918022ff4155862f0ece) (ReplayFast.packedGroup 6 0x2fd460a8c2918420ce41f587670876308c209869508c20a7c5bf889d850a24623b3c0571de519ce0ea8f9d0dde0cec05e80bb0b9e158c7c08ebb1d7e067402b8f0d198e32f466183eb088219cc1ed46ef83aa3e0419d8ebb1d7e3c34377889d06763aec78681d51f023afc0ce80570c6218bc52989c3015625043478bf5182a0ddc3808339138e270437285930ecd25060db81d506763aec786889d14a63e0475f819d00ae02ac34587030d922ed43258c79195a090c4a08c42976b3e0419d8ebb1d7e3c340ce805701561a4437e86d5036a22741ae8bb517b60ce45ea4bb59f020cec75d8ebf1e1a067402b80ab0d221bf436a889d06ba1a2c38186c90cf206d40ea8a530c6632d46358c2f048600d414e82cf00ce3c6c09f8e85176932d67c0833b1d763afc0ce8339045a09947604a539f020cec75d8ebf033a015c6158c7f036e340474180ab0d161c0c3648cb512830a0c167489d86763aec78681d51f023afc0ce80bd00ae18b444e8941181e30ac7b281b5036e2fcc68080eb1d0602ac346868f0e0a1c0435386e502fa134c679841719d20dec1c48a4b87aa0f9466c494180ae3e0419d81d51d763c3444e8ebf033a02f431689411496164c4e180ab0d1e1c04372876714a6301c20b8c0516630dec1c48b3107a91d9e4e180bd00ae18b432585b70ece06dc611841718420dec1c483d707ca307a3b3c0bd00ae18b4676841719c20dec1c4876693873e8422289c294a70ce47c0833b1d763afc0ce8057149f02ac34886fd0daa0d7a525c5ff182a28360da81b70971250675f819d045a250460a8ecf036a27fe7a48bda9283067419c8e470c96250436187050d1a02ac7d089c3888606dc67049418c6218cc317826d0596179450641fd83fa07ec2f9489d9d763afc377cf9d1836300466181b517c203ac0ce8a2b0cd90b4e19d8ebb18de3e0475f80bd00ae18b401a81f5002e09ac1bd859313fd075605e80bb1ee2172c0ea82d306c62502169cf71067602f405d85cb0c6207041bb81d505a63aec7868f811d7e067402b862d0c6618bc44e86ef181e31fc7b289171372270414f8e8f08061a5467946ef9f020cec75d8ebf033a015c377489d9f020cec75d8ebf033a015c66586ef9d1e16c62d885b5149d0b4e05e80bb0b96250416580bd0176172c19d8ebb1f0218bc16989c11eca08fc79142d3859602f405d85cb06763aec31782d3138e16bc63f828319690b4e05e80bb0b963e0419d8ebb1eca099475e41d58c62070419d80bd01763dc42e583771d763e04316862f05a61bbc5298a2d1386292c1328c7f17f631bc325817502e231e40de8bdb02860752377cebb06c63d5463742d386763aec05e80bb1ee2172c786863103820ddc7c0819d00ae18cc16983630dde3004042818f053e2272169cebf0c5e0b4c52989c3149616e47b28cca8ddf02f41b18ccb1f4a10fc22186ee9f4b3e0419d8ebb1d7e067402b8e8c9ee318c43198f710bc93e8e0a18f568cef19dc674843b19e53e7e66181bd17c13e2634580aa9f071a5465f4f71867602f405d8f6b847e173a48bc3630672245a786cf7d055631ba756c0ab1d1a1a2c38186c91ee631bc1418c369d2b02f405d89489d173afc5fd81f917bd3a1e06685df182d0cee05e80bb1e8a0cea5ecc0ab06c63a2c16a46b385ca09ea19dc33b070f0e1c15b82b918a10e1e63282b519950cee5ec8387036a3e947c0819d0176015c317833b18ca303c6158ccb1a023a0c03f80ab0d161c0c33c86b31d0e31fc13f827b03e208041408c49006a2f7c035821b0afe3412743cf81181e01fc0ce80571d0602ac34687050d861a9c05e80af0c5a0ce40fc826905023a1c0bb817b000a134c679841308323bfc322c69517490cee5ec8fa51f020cec62f8cc31816191463c83391d2a110c6704e958c8a31e40fc8f81181601fc0ce80bd00ae18b4055868d0d1e1c1438086c30dca09bc2c98ced082e33841bd83890ada1d9e7b88cd28c8b3e04605807f033a02f405d80570c5a18bc13f802b03e2105c676843f17be15b4670433b97b20e1c0da819d00ae18b431884451d2a0ddc19d8f0d00fe02ac34787010dca19143b38c1318a23164626864b1f051d9e7b58631036a0ddc05d862d0c5e07c40f9876704fe3ab43258c1518ea3e0e1b184d314613dae222819d1ed3015c03f8e9a9e1b18c41c381b506ee11147c0819d017618bc5fc8c0117ea2ff45fd864b06c609fc3c581f11f3d0cee3188387036a3a541bb84451f020674040833b17f230045fa8bfd03f20d8c7cf4e95888a2f647c0819d017a015c3168e95045a2fe47868ebf1e9a02ac20b868f1e1e30141bd83890e02300c3728f709e1b3e040ce80bb00ae18bc13f829503e22df403e8f0d17bd3a562228bd9070e06d40ce805700fe02ac34786910e021bf437286f50676191474a8c1b17e2308a74ac44517b2067402b807f01561a3c38086e50676191434886fd0dea1a2c3818685017618bc7b4864b1d2a134c63a827b052a0a047c48b9a9ed301fc05d862f18de09ec14a82811f122e4274ac19d0a152fc632584d30a152f763168c6f18ea192c2698af08c8b02f405d80570c5a18bc20b802b06f60e2413f8c7118960e14639433b888a2f640ce805700fe02ac34886fd0daa1a3c38086bb0dca1a3438286ed0d161c0c3428387036a02f4316833b0826))) (q (q (ReplayFast.packedGroup 6 0x5e60ba816d172605dc0ce805702f206fc7ce89c317c106fe0ba81be82f305d40b782d282eb2e4c458416d82da05dc5da89411f020cec75d8ebf033a015c0ba8baf172605dc7c0833b1d763afc0ce868d0e0a1a9c0bc80eb17c105d60bb8bb512823e0419d8ebb1d7e067402b81750d3e2ebe0558bab98de0acc665469f82ee067434787010d3e06fc27e8f9d02523e7a0dfcb931f0206fa5c9c177176a25047c0833b1d763afc0ce8057024a3e7c6378ccb056602ac34687050dda2e3c76b8cbe971f3e0419d8ebb1d7e2ed40ce805702ee25046658c6f056602ac05e862d082e2f6c1c48cb882db17fc0b68a0d05a705dc5da894103aa3e0419d8ebb1d7e067402b8c6f1996306c159818d031e02ac5e08b910d1a0a645d58705186e0a0433386c305a5142e325850a916306dc7bf46ef81561a2c381867900d510264a08f81017a18b474a841717b60e24601417b8832104a094c057028604a20bbcf8106763aec75f8bb5033a015c4a08c2f01561a4437e86f50d1e1c0434f8b8f1d2a05dc4588c7e82ef25045c78e951f020cec75d8ebf176a067402b8c2f01561a3438286c3067205ec134828102ed05ee4a08f8106763aec75f8bb5033a015c61780ab0d161c0c33c81d5000e10241f5806a82ef05ec4a08b8f1d2a0ce419d81d502ee1aa61f58409848e32c20bbcf8106763aec75f8bb5033a015c4a08c2f01561a3438286a70d161c0c33c81d5015e09040358005006200d40bb8c11175e2e0a136c057172505ee4a08b8f1d2a0ce47c0833b1d763afc5da819d00ae30bc055868d0e0a1bb436186a7015e06d40db817b17ca334c5f68d0119da0dfc075859302ee09b420482810832021c04d8b9c82f706dc0da8941171e3a5419c8f8106763aec75f8bb5033a015c61780ab0d1a1c14353817b00a201345f28bed17962e74075819102ed05ee0db81b512822e3c74a83391f020cec75d8ebf176a067402b8c2f01561a3438286c302f607c41378be51ef505ee0db81b517ca25045c78e95067206747c0833b1d763afc5da8057185e02ac34687050d4e02d40bd802d01ca05dc65a86ed0d862fcc6768b9d07023af20bdc941171e3a547c0833b1d763afc5da819d00ae30bc055868d0e0a1bb436186a70bfa18bc2ff801f06f60e445f8833902f62fcc35481b5036e2fb467680eb0b2605f40fec1fd14211aa619c8f8106763aec75f819d00ae02ac34687050d8618b431786a9037a1bbc67646a986723e0419d8ebb1d7e067402b80ab0d1a1c14361862d0c5e1aa43778bea8d530ce47c0833b1d763afc0ce805701561a3438286ed0d861a9c0758177196a1aa45bf8c231d7b164c136808708111aa60ea833b033a015c0a186a897e7075419d819d00ae34040db81bd18562fcc0a18cb50d5105ee2ff84fd02f606d425c4e9586763aec7c08e83845a3d34607417b833a05ec65a8e83031e2e9c6154e8397362e94269840b8b26102a65ac0af1f2505ee19c862f02f6134c679864b117d2fc65c78f8106763aec75f8bb5033a015c4a08c2f01561a4437e86f50d1e1c0434f8c7f17f622c663a8cb5182a2fc47c0833b1d762fec0ce80571161391e316864b09a623ca65ac19d036e2fc65f88c78985f0ac47bb4b8f976a25047c0833b1d763afc0ce80bd00ae18b42098417084a1a5420c8b8f18fe31c415c8b9397b602aa5c7c37b003e00a45da8f8106763aec75f819d00ae0ac40558b8f17b6300c5c9803117ca3bfc0da8c1e97cb13f47bf4bdb8d161c0c33c805717a92e3e7c0833b1d763afc5da819d00ae0ac4055868b0e0619e45c781b719a62f5601b83e500d52e3e7c0833b1d763afc5da819d00ae0ac4055868b0e061b6c33c8685171e307c5bf803707ca0e840458069092e2ea409d811a971f0ac45da8f8106763aec75f8057171e06f46058cd317b62e725c7c2b1176a3e0419d8ebb1d7e015c5c78be516f62f545edc0371dfd2e3e7c0833b1d763afc5da819d00ae0ac4055868b0e0619e40ea81430d52300c01b83e500d11aa619c86a9031e091c5c74bb592820cec75d8f81033a015c22184410cee303c63f8d010d2a332c0db81bd174a0ce46158bf3031e270e0a186a892833a540ea48b1837a3e8c5ed4673882e31d20eac1d5190a0cec75d81d518ce3e045fe80bd017618b431783390ce63b6464d85cb1932322c1f584410876325464781b708261a5460b8461171622760c788b08ce707543398c8a8ddf164c50889ef03fb09bc32384d503f910161588339002600540be840504dd19ce7c0833b1d763afc0ea8c670562067402b80ab0d1e1c0437280bd0c5a32641f5867307ae0dec1c08f628ce702f405d85630aca3e120eacf8106763aec75f819d017a02ec02b862d03aa1bbc2e785cb0ac6174433982ab128206d40db889d01561a3c38086e51386294c76f8cf107ba0dec20b4a5387d61d9a4e1cf8106763aec75f82ab033a015c055868d0e0a1a9c05e8c0519c231cc5f4833901d605f474684d3050a3c9c66d489d8c660cec75d8f81017a18b4317889d180a33846398ce5087a0ce466d84131e4e1a542078461050a0a7c66783f112312276319833b1d763e0405e862d0c5e110421d8f9918f233fc676833907d6104c34a8461173a0a7c44e49418ce60aac05e80bb0dde172c319833b0b9e158c0ea8f811d763afc0ce862d0c5e) (ReplayFast.packedGroup 6 0x2f86047817317c232f47b7807f0356332c159805701561a3c38086bb1e6a3142593c62d164d2f860b9876d011e06ac03f833917c2192c3178a110bfa15e450585ad142a05b45e0c44717812f865f080c50c892f8663281f9056218b47b7805701561a2c34687030e0a19e4361826917b6326c5e5828507122e94215841497b718b40b68b27888e038c5938416867715a4682408f811e0cec527cebb18dd0cee0b9808f19961db47b781ab00fe18b419d8a4f017e0a9415d8417197a314464283890ada03345f08cb8949f0cec3b6862d0c5e3392481c5af0b663a740b88902867731bc047c76d02e63dbc0d5807f00ae18b452780bf054a105c1c4808f1d760af46398c7118ce00dc1f280cd0ddd023e3b6862d149e02fc20b802b054a18bc19d82bb04fa023c5eac6951d0d023e14081730c5a1db420b83891ede06ac03f805701561a2c34887030dfa19e436a8bcb0c961a541af807f00ae02ac34587030d0a18b4209841902e2023c79b8b850ada3c1a5e5c05719d22f5466c433b82e631fc5e580c50675293e3b681731ede06ac03f80570c5a3a545278ebb18e630bc055840f17b631c274ac16d0c5e030c062833b04fe008c7634a4f82e60e1c316876d1ede06ac03f80570c5e02ac34587030d0a293c5e58ce584fe00ac66bc447082d2fc6018808c9797192c0b98f6f00fe06ac1c3805701561a2c38186850c5a1db42fe85790c5e31cc625856d141605c419d8447006205ec0454a4f80fe18b43178c7f04f609fc140802b040210546248419085200d40468ba48edb134c65f84d3179631d43b682a502e633cc7b781ab00fe015c19c864b17e20af464780cd149d2fc60b984d319e6192c5e58c7506721db415281ab18b207e402b835f1d6e1b4a5e5c1731ede01fc0d5876d054a015c26982bb191e033475d8c5919e63c54783476d82e6134c679816d17962fc465f8c750c5e0ce4325876d0182038c5d74bf182e6134c6798bcb18ea32fc19c864b17e2336c3178f0919e215945054cb18d261be437f8cf305663dbc19c864b19b633cc5f885d10b7e15946784bf18c5e28442fe8a150b5a15c45054bcb89a62f2c06680c5191e0a545cd4be580ae3a4a5e5c17309a633cc7b781ab00fe015c3178ebb04fe31640f882b71d3505ce03f816d00ae18b40b98bcb17ca113c5c7841719c231e41c48cd3006e0f9434a8b9d018a28ac15282bf058a325462f828503f209a4035867d0d8928ae227862d082e009451585ca97cb2f2c03f805719da2f9415282bf058a0b0c64a8c5f198631e406681f90352338421d8bdf0ad233fa5f2c44b179633b403f816d0b96177c64a867319fe31e45f281a919852f9615385cf0ac633845ebc0cd0876294a5e5c07f03562f2c15282bf058a2f5c65e8c8518a22fcc6634bd797960b0c16282bf054a02fc26981ab02e601fc3168cb108261a54212841706f62f947438bf108ca11845eb8cb5199e0fc46724cb587d60f9466b4bf180ae17142b18cb518ae2fc46454cb580ae110477b8cb49d0f03340628b8a996b015c37286bb07ae0f947738c5297cb06ac03f8057067631cc63880c5006211045f24cb1858a0afc1528c8f18b233c466d8bf3819a11042b48a5297e307e431785c50ac608c45ef86bb0a061c0450a86c50da609a4165835c97cb0f943774be187ca1d9a5e5c4d302da2f2c22585cb197e2f063168bc097af18bc4ea84ff13992f2e269816d0c5a112c2e58bb51783105c0128a2a976b05b422585cb0bbe19cc5d780c100c63d12339c62f04fe008c3394baf991e31d431886330c5e038406b8c2306ee2e9e5cd829f17270a1448b4a2b8c5a2eac20946738c6618bc13d827f018208045c9417580260f520b9c17302ea02dc5d74175998618bc19c8ba718f2008c13f417382e205cc03f80570ce605d415282bf058610246378a2b190a031401882851dfa02220bac44b02da18b42e581750826105c2348b27804a03020bac1750ce7134c316862f06722c9c0118025016e02e413f8672975f330c5d3c16d0c6618bc19c8c79058609ec13f820108962e9a5d5c46901812c9e2698339164e31cc5c78cda974f172c06085df1727035c1514b8f8c5e0b0c13f802b0c5a113c20b4b278672134c0b8817300fe05b402b862d08822c9c070844b138631d419d8413018a00c4060841901160a9477e4b278882134c03f80570c5a112c4e18c75182a0cec20980cb0062106477f82a505560b4c2e549c3889617f475d82c31e850756161827e82db02ec05e8f8102da033406281d517fa2df434a89491d2925062e585df191507560ea88b1836e06d47bf469f8d2a2e72204ccc31722134c7c1433b98f22e1c269869518e90b4e2ef8c6683ab05b406580c516fe1a54611833b1d7630540ea8c2b0b2618b43178c1b05a60ce41bf89ef183e0ffc21989d885a705b406580c516fe1a54611833b1d7630540ea8c2b0b26033460b80a11f023afc60d8ba7067230940de8bd701d60b4c1208c1085a7015c01a81f5164e09ba0eac16d019602f405d8e870b9505e66108677031e3c9a0b6c16d03aa05e419d41fd867206fe317859303f905e61238ca482ef30bc5d5417589a632fa0b6cf8106763aec75f819d00ae25045da816d181e2fec20482b3015505b60bb894106763aec316862f02ea05b40bc89ef18de332c5c78593197d)) (q (ReplayFast.packedGroup 6 0x3dd25edc2bd05922502525c1fd056201fc0d4805701561a3c38086bb1d26315a460c1a900fe3d221c1c45119d10d760fe82b100fe06a402b80ab0d1e1c04372868d0e0a1b0c04784fd06ba06fc37f838307a91bfe1f48cea87070e0c26b4405801201aa0dfc339056201fc0df435d91820d7467982c517690d760fe82b100fe06a402b80ab0d1e1c04372868d0e0a1b0c353840506ba0b1437f48c183fa0ac403f81a900ae02ac34787010d76230462c8ee70ad233c2460c1fd056201fc0d4805701561a3c38086e50d1a1c1436186a7080a0f541f583e919ed0d760fe82b100fe06a402b80ab0d1e1c04372868d0e0a1b0c353808f080a0d723b3c2bf1e851bfe50283d486bb015c22483d507ba0fa42b185cf19f507f60d4808f00fe18b431781fd089a104c20b841900560e241ae8409171e09fc13e82bb05021bfc6748c8b199e00dc7938f1317b51bfe2218cd90c8a2f2c01b8f5d01191026316844d082e0e240b68517082618c46398c7108860f9463f86951456390422f8b87057e30541bb818f18ce0d8c460435d8c5a113420b838906f600ac02b862f06ba3aec5c7827f070e0aec055868b0d1e1c0c38086790dca2f2c37f840918ad1bfe02b83d507ba0f942b68c5286bb18b40b6844d082e0dec02b8c730dfe1b94380868f01560a945158c2e83fb023c0fe86770ece0ae40d4807f00ae02ac34787010dca0d7475d8c7518e63aec1c086ff80ae3bec1ea435d8ece0ae40d48a4b06ba1bfc04781a900fe315c15c80570156102634787010d761a2c38186c90572015c3178c8b08122f6e15c862d059e0d8c5e0ce4118411bfe15c807f0352015c055868f0e021aec37286ff18b23c5c118801507b91bfe03f805701561a3c38086e507021bfc5e083d497ab1a2c381867900ae18bc13f8201185a00d40358bc187d2317237fc38100ae02ac34787010dca1bfa1c2c1f117bd0d7603f8057015618bc15d8293052a09ec13f828103e20d741c28cda9707038c06043858d1a1c14333868b0e061a1403f8057187a2e5c01a838486bb01fc02b80ab0d1a1c14333868b0e061a145c180350d3e31645c2838106b91a7e02b869e97071a3438286670d161c0c342807f00ae31045c1838100620d761ae808894970ae403f81a900ae02ac34787010dca31d46258c7300ae3b823b3c08f03fa33cc33b8c7f1d760e1c0d4807f00ae02ac34787010dca33a41c08767140b0fa467d476780ae0f52169c68f0e021aec63f8ebb18ca0e1c02b8f8703e608ba0fec1a900fe015c22881fd1d760b142e58c7314961d9c37287010d1e02ac15582d283fb07f450a8a0514971b544e18c728dab10ec36a4a1585560ad46264a0588a206a403f805701561a3c38086e50d761d9c6398a0514170b0c7c54673858619ca502c0570c5e315c63982c31dd51d9e22880570daa0e041ee83d50ac60fa42e782c318ed1b564e18c7483fb11440b9c2bf1291023e0b9808f03fa1d9c2df8cc28d3f15b45ef45bf8d3e01fc0d485be8d3f031434f45bf9a020acc3168ce10886015c055868b0e061a142df8c950d2a111c0bd8b9c8b7f1b546808ce108860acc02b80ab0d1e1c0437285bf1a02338422180571da6317a3b3c173011e34040fe8ce1088601fc63c8ebb18be0adc2b68a05198606a43b34a05811e31e40fe80cd1d2a0aec64a47678daa1d9c67046d58c5a33841f2840f19a507f60b9808f1a0217f43178ced03fa03340628c95173a330c14a8c790b260ce4670857119fe159450243ff8ada281214ac2bb052907f60478ced198605cc0478d01087e01fc02b81a9057202ac34687050d860ffc75d81fd18f10ffe0b9808f1a0210fc03f81a900ae0ae4055868d0e0a1b0c62f83ff18f2164c19c81f904dd0ffe0478c5f02e6340421f807f0352015c15c80ab07fe325436a85d319fd16462c885f28edb1c043728ee08dff15b41ee46d5857202ac34787010d7618bc349ce8d08130a0413e81f1045d0ffe34687050cce1a2c3818685011e01fc02b862f05760a5413d827f173a0a040f88031070b2fc404483ff06bb05bc00b408f82e61db4047838506ba292c04781730eda0e141ae8ccb05663dbc0d5807f00ae18b4055868b0e061a143498c85141610220bdc28502f51a4e3b683850b7f05b4231c2bd164d0d760d5807f0672118c15e8bd50c5a118c05f841707120dec15e82b104c23dbc02b86330c5e02ac5f0868f0d221a4c32587010dfa1be437286d50dfe0d7434a829f124228542df8bc10596322a50ac62f0c66284431885ad0bca28525e0c0570b7e0f5c16583e5190d118e231816d00c6030c76344638562018c130862d1ede05b402b86330c5e02ac34886fd0daa2f6c5f0864b06ba1a54207844717820a7c20980c1142a248423182cb190e27541f28c8a97c33dbc158805701561a2c3818685193618b43228a0b850a111c0bdc17b17e10e16047876d02e62f84505838514970314204438582e61db40478be1141618b405f841707120dec1528f6f035601fc02b80ab0d1e1c0437281731996015c65e8c51070a32e2505c62d017e105c1c4837b054a17f42bc82611ede06ac03f80570c5e0ce41638a4b0156031479386450c96282c2b68f10949717f42bc862f1496192c5058a110b5a0b7450a4a4b8d1e1c043728f6f00ae292c6744be18eda05b45f08b2717a9) (ReplayFast.packedGroup 6 0x15c076844b02ee02ac0778449198503be34687050dda112c14c8ebb089216fa076c299057a3aec047807f02da015c225817701561a3438286ed01da31bc6658b27081632fa076c07f00ae02ac34687050d4e023c316862f05a60ce44f789f504da05f4325864919b203bc076840f196216542f945bf811e01fc6808c790b7e102c676456b9d12076a205c38108150b4e34886fd0dea023c28582d288c706a40d58cc28533023c0b6829901c6118c21c856a88c70a64071808f02da118c66184490ad5118e14c80e3011e05b40d584630ad705cc65e8ccb18a218b42fe862f0ada15e43dc8aeb13da2bc406085af05762bb463782d904ca24ca231c29918a201fc02b8447089632fc65e838719960e042b680ab0d1e1c04372846307ad0a66047816d053210e42b587670f8205e6316843902da145c04786770826103c720845f199e05e466f83ef119d1f06316843902da145c047816b0c5e110c33b8413164e103c22f82bb196a3d944e5456b887215ac7b78d010886293a2b5c43902e50a662b58449035201fc02b816d0ece0e1c055868f0e021b940fe86ff0d161c0c35686790c5a145c28c8e411842337c0a781d71f1e063c61e8299172d07f602b8ce9140a07f22b5c08f02da18b4317889702e615ac62f8c650c96038c4fa87c101820ce47b0456b835201fc02b889702e60e1c2b580aa988331e4617c0e3178128460c78e468ad7023c0b6862d0bfa18bc2bc8a4f0ad615b43dc8aeb13da2bc419c864b0b5e31e45088aec8ad71a3438286a70352023c03f862d0c5e3404169833913ea05f44f6864901de03b42b585f2912f112c1c38405035201fc02b80ab0d221bf437a808f0bfa15e444b81a900fe015c055868f0e021aec05f808f0c5a18bc617856d13da2bc419c864b1dd631e2617c1a900fe015c055868d0e0a1a9c047862d0c5e3404169844719620ce44f78bf193ea05f42ca864901de03b42f946e38dc61c143764bc1857603020bac17502f9293e31685fd0c5e338467485790c962bc44fa8af70f8216b419c8afb18e6284615d8a109497015c055868b0e0619e4035800717bd2846317827b05d30ba4060494981be079a44bcc5f0a163192359c04d012d101605f808f0c5a17f43178ce119d215e432589f515ee2bc419c85ad18e61acc57d42b398960a545c241fd87aa0f6c1bd838113b23c5c679416f97220a54637408f811e05bc0fe80cb124107f60b78cbd011e07f40b7807f00ae0acc20288971996110c6428cc112420ab41f4819f029e22ee055868b0d1e1c0c38086790dca01a400483d4912f023c0b6816f00fe0b142e78a4f0ac63d2c5158be1190a3df46638bd7197d101615981fd02de023c03f8057080a332c22186ff1176292a202c16f08c607f415986a9080a10ec047862d02da145c0b786331e8a0b0c6428cbf18de1a54720841317220a7c60d845f031e0a1444b46a98bfa0a947a1440582de1014231c3e91981101603f805708c602ac345868f0e061c0433c86e5080a0f52231c16f1422023a159c08f02da07f40b7807f00ae2f042318f4b1292332c33b8a4f05662f8405586a9197d2f860cf8c1a8d530e0402b868f0e021b9435483d492930af44a44bc183fa05bc047807f00ae1d9c6658443070e1bfc525c6e50e021a3c0558a11833e24867a58c1a8dff110c02b892106f60e044ec8f170dfe0f6a4ecc62d082d2486221805707aa0f741f4856d18b924662e8862f142216cc45fc62f1d3a281a45dc2ad056e31320b7c08f0c5a05bc0658bc1011e05bc06580c5117e033444e83fb0672030c0b681fd12061a5445d490380c60af406048bf8c5a39045bf48bb8c5a17f431787670af239046118c2b1826164c1ff489d8c5a3b521fdc62d1c82305414a8b7e86bb31fc14a8ba483fb112404741bf8d8606fa0b7c08f02da18b4319862f03fa098419c835d089a104c28b816f07f622742318c8b1e4e292c5f08085050a33a42dc829f12412276316808f089a05b428b82610c6618bc44e876719163c9c04282851c820a7c610818f11292276316844d082617f43178ce90af2390423281791176240c45f43fb82de023c0b6835d03fa0ce422183fb0c8a199e1628a2a8c8b18b42268417071205b428b84130672098431886330c5e1d9c34a8e4108ca117c14f83770c8a32d44e88919059626d2322c62f190e2e2c60b83e511390fee316808f089a105c1c4816d0a2e104c3178cd90c8a0f94720845f113a30aa0b7c62d011e05b41ae844d082e0e241bd8413083207f415881a900fe015c055868b0d1e1c0c38086850dca0fec667803702de315c2318c8b1e4e0a14046416f86ba18b4047844d082e0e241bd81fd056201fc0d4805701561a2c381868f0e021b941fd8ccf006e1a3438286670d0a07e400b816f1e6d0fee02b8cb507a90d76047835d0706336c04781fd06ba0e0c316816d0872145c19c862f07f6100c4ec8bf10cee292e1628a4a97e310e45f087670ced2f8631686310c5e322c7208c2106ee2f6e1b189c0949711942e547678bfa1d9a1c1c62d02da10e428b85190352015c21d86770dfe39045da8c2319d60afc0a78c8f06c601bc79681da86bb07f415881a900fe015c055868d0e0a1b0c1ae8383037e336a1c1c35d03fa0ac403f81a900ae02ac34587030d92023c1c18ce914960b142e58bdb1e96)))) (q (q (q (ReplayFast.packedGroup 6 0x27b42be89f282eb05bc04780e9018a055c0ba8b9119961a5465f859318a2332c31685fd0af232f42b68aea82eb18bc316808f02de0ce40ab89f513de17f42bc89ed0b6e319419d8ce882df023c07480cd02ae032c316816f113a321464d8c67192a3aec3258c4d02ea3b6c578417581d203340b7815718ce3aec73c416f82da023c07480c502ae032c2fe835d07f605bc0ba80631d760af463c8b27170609b463e85710aca2f720bac0e9018a0acc06583fb02ae0d740b6808f02ea293c31685fd0ada15e43dc8af10c9631020bac08f02ae18b42fe8579080a15b457881750c960fac67f41758c5a2bac5788a6d0b5e116c2ca415782da112c0b980e9019a05d464283390c5e023c31680c30ec6030416280cb182e18041908319064603b60ab81e481d303a4076808f0c5a18c431781fd07063dbc1698179067227bc4fa85b91a0239041bb8c2b0be70d8c4dc417981d20e0c7b78ccb1986110c0bc438383fa03a40b6838300c60b1451585f3197a10ec65f45f38872172c0b68a2b011e18b43178339176a27bc1fe80c108d2275a1c1c383197a0e0c2f981fd01da023c31686310c5e0ce43228e4106ee26e41b18c208c8b19140fe85f3067218bc047862d02da180418c8323064e26e41b18c2501c20792322c08f01da03a421c81fd0be60e0c19c864504c218b4319862f1e4e1a54142829f123519160fe83390c5e023c31689f501d214044f4843d09fa09840768baf02da18d4300863106420c6409a832303ca14c21c1c5f303fa03a421c808f02da18b421d84410706330c65f851712421a54207841308be2e4465a818f119d0e0e0748441087603b404783390d2619141c1469384c218b4319862f19da1a5414f8b9d0ce70a1448d45f381d210e4076816d0be60b144a08a2b0876323a2f9c0ed190a07f464580e901da10ec2208c8f0c8a32520fec0e901da023c0fe8f6f05a617cc221817919c117ce31686010c62332c63f8d011d7639041bb8c2b19f60d8c0a7883f08130c9c18c42d39db2326a0fec0e901da05b40bd8c6f18e6110436a840918f105ee21c867282eb19cc63340e982ea03b4047807f00ae0b4c0fe8ebb1e1a02ac34687050d4e1b0c2f9869302f603a465e440b81ae026a074c26d1e1a0b4c03f862d0c5e0ce44f7817d002203a41348281050a0a0c79386ff0b26336a0bdc6930be60b4c03f805702ea03b40fe8ebb1e1a02ac34687050dda1a2c3818685011e18b43b38ccb081632fc34a844702f62e423b3c6930be60b4c03f805702ea03b40fe8ebb1e1a02ac34787010dca1a3438286c30d4e023c316862f067227bc4fa817d00260044074826905020a1414186ff0b6e0f7237fcbd3174a312402785be8d2707f475d869318d51aa62e98afa8d2707f475d82d302ea03b47868ebb00fe0c544ff45f385a601fc02b817501da07f475d8f0d01561a3438286c30d4e0b142f986930896173c2b18cbd14a6331a349c2c500c6023c03f816d067205f40088269050a112c51585cf01822ed42b180d717422f5c5cb45f3858a3aec22585cf0ac631cc5298c7c83fb07f465e81fd18ae07f4169807f00ae17cc1c380ab0d161c0c364817501da023c31686310c663c1c674869315ee16b42f28afa8d2718b431785b70b6624cc4f741fd85a601fc02b85f3070e02ac34787010d761a3438286c30d4e1a2c381867902ea07f4349833918a23cd466546938bfa15e4047807f0c5a18bc4f789f502fa27b400880e90b6e09a45e98bcb05020a140288ba50b7f035c04a41fd8be617f42bc838705a605d4047807f00ae18b431781fd18a231bc665856d15d62f7c57881f10b5e09f41408e8c83fb17cc169807f00ae0e1c055868f0e021b940fe8c6518961bfc05f8bd483fb17cc169807f00ae0e1c055868f0e021aec0ba862f0b7e1aa40fe85d10d2507f62fe8579011e18b40fe856d0f8216520fec07f00ae02ac34787010dca07f2354cf3318fd16fe2f985fd0af20b4c03f8057070e02ac34687050dda18bc05f8449088e16fc3b3827e8b7f31fc2df856d17b917ce16980ed0d5217cc7be8cbd00fe015c055868d0e0a1b0c3538175011e0ce40be801104d20a041428283140a015c75c45f3889603b40b685f30ce631ba2f9c2d3089605d407682ab112e17cc63e83f318ed1aa635480ed1efa05d4047807f00ae02ac34687050d4e1b0c4e58c51067205f4008826905020a141418a05970a3c2c61649cb8d1e1c0435d8be48d53112c4e186a918de06a477d85f28ecf07c47b4417581da05d464542b98ae62bc20bac0ed190a06a403f80571396326c15c80ab0d1e1c04372808f0ece3aec0ba476799361d9c22486fe939703b464580ed190a06a44e1817598ce05d41f48c9292670d4416a489782da19ca3e0cf0115d51d9e2fe85790c5a32146268c9b192a1926325856d15e105d603f805701da3df4055868f0e021b9434687050d4e09840478f5f02e917ce03f805701561a3c38086bb0d161c0c33c8c4b00d6001c11745958c5a2bec57985b715d9118e642817719350a6603586790e061b841ea40ed82da0a6403182bd01da10e45c140ed81da0b4e0d48be11e96118a076c0ed05320af475d8063011e05b45c1826d889231cc0778cbd19c205de316862f0672192c4fa40ef889633a2076c299057a03b4031816d170503b614c8ebb00fe) (ReplayFast.packedGroup 6 0x16c21e84d30526057c19b8041072301ec128829d0aea026423085c4866f01bc5a7815f0c5a390463c80e100fe2e1c06480ab0d221bf437a81e70a32141a11ac44b01d228540d4807f00de18b4318862f06ee08d45a68c4b189a304c02f80dd06720d8c0678761138226e4200840309a626dc0558c5f0d16145c381851908be1ab40ec81db031a063c09d8bb3170a012403d42358c6203a41bb844b142a18b404785170a3209a419b8339072208d4037862d0c5e2d145b58363138226e420089b70866117c5af89b507c22d8a1c8c0e9011e28543188377089618b428b851904d201bc11a8b52866f01bc5a782358082017c30085fd0bfe0a4c1908137026a38f41c88251046909a602d81a900fe18cc317829f0be60ce40fc8337080a19145bf82850192247413484031e5d19163128339080a18d4319862f06c6033c48b89c1115e0a1478d840108062ea402289b7118210dc5bd81531c791896037862f168a2e4c59c4337867201bc3178b53182e2e2c0c78895050e0cdc61945f3835201fc3168c67170e30540c780c906c616460ec88c711861ac42018f1e87ff1a44055408f80b618c40748377142a06a403f862f06f60fec1ff833909aa118c2698c2506c6033c4e0840301561a3438286a70d86023c1418c4304a232b2231c0410c620ddc2fa862d0c0217f4319862f052626e4190836302b238f4128855f183e30442318c2889ab01042fa862d0c0217f4319862f192a134c149832102b238f41288c870abe30cc64c84638a9a27aa1ffca15035201fc6338c1518f2033c21e80ab0d1e1c0435d8f3e87f718cc317829f07f60ce41ff840509a630945c98b9c880b18b431789b912360d8c1428b7e87ff18b43178c17171632540c784d311690fee3168c67170e305463c818f06c6134c461437b80de18b43178b4f16a62d1472183390be50d762ba85c4866f094464142958c660a7c316862f17162e74269891b1e360944149c601063108d6108802c82ef01bc5ba8e4316da2d140bb8b4f052a284459c416d81d60ad402d81f9046903a63008321027203a4037829281d318bc07482bb04fe008c0b682b381c60a6622480c082db05bc0b685fd0af201bc3168b4d16ea2d8c721864916d90a4e0b68b5a84db3bf404642359f3608d20bac33709aa191c2c840e981d205bc0ba8e8283cb0b6c060418b85ba03020bac17502db18040b6417580de17f43178b4d16b62d9c5ba83390b2615e41ff8b6282db094c18c40ef8d861a9c269806f0c5a18bc5a68b5b03f20ce45f8826e81d301bc5a7825318d5023e134801103f205f462c84d318bd01be037808f05663002037c0ef011e05b4316806f02ea3aec0ab86670316068c074844d0a2e39ec748852917e9062e316808f02da18bc2ff818b04da30120c5c62d02da18bc2ff829303ca023c02b818a8527023c02b8e9103172ff475f8c0f019a110c055868f0e021b942238b3113b105d6037808f00ae05d404f80a701d211344ec8e7b06f60e247488c03180a32d401b829882eb03bc50a862d011e05b431781751916301462b80cd1d22062c079835c82eb03bc037862d02da18bc2ff817504db3a440f2c18b0052105c22684b882eb28540ba808f00ae303c5fe8bf91e1e110c066844713b20e2460183e514961994006823082eb023c0b68057089e2e3c4ec8029071239fc6018bfd180a2fe45fd803707ca033403586790e061adc0ba8ee680df01bc0f2829300de09b40f2cebb056607921c3cc8f18ce164c64d426d81de01bc1c381fd0cee023c3168c0f180e2fe4136856d0106023c5fe80cd14a63032037c08f02da01bc7538c04852707f4149435d97d20d745e3406f80de0e0e7488e7a86bb04fc751406f889603bc047862d17fa301c155808300de0b142e78563181a2f5c136c1a301d239045fa406f870210ec077808f17fa03341368c090c5a023c02b83e907aa1b8438186791c8201bc0a78bf484db023c5fc8083055603a46058bf31819055e7be8f0d18cd03be047822d02da18b4317816f01de3004665818b0052055c2c98cd7197d055e0778157057631ba077c16f02da03bc75d82bd1d4e09b2077c0ef02da3a9c14942b382da3a9a149c08f180903be0b7838701de023c0b680570c5a18bc1498417005600a41bd8e7f181e2fe4787844307ba1ba437c86bf1da2023c02b8ee717f50a4e0b783870c020acc33b808f00ae303c5fc8c0703ca15b41c0829307ba2fdc37481f30df21afc11841e5811e3a0a077c0ef017e05bc75d81e504d90cee040866c84db023c116816d181e2c9c7a640ef811e112405f822d02da18b4317826d01de30140c5802704fe31cc2c98b2719b509b605f816d164e023c074816f070e180413682b39d220c82136c439017e023c116862f181e2fe46038f4d01060a5413f8b7d03e2031434f41fd9d2225120f2ce9102f31804123831a82eb15a460641739d5619e20b7c44b02e5055e047816d0c5a18bc6008c6f1dba062a074c1ad03622fb47488c0a811f03a406680cb011e055c0b78175113a118c64a417582de05b404781570c5a17f40ba82bd164e05e46658cbf197a164c66385710aca2baa0bcc16d011e03a40ba82bd164e05bc061862d0c5e0ce44f78903089205e40bb8f7882f3023c0ab81750c5e18b42fa85fd0c6218cc12082470ab634142b8862513d6)) (q (ReplayFast.packedGroup 6 0x1fc66385671e0d05d666184d3199632142fe86310c6617942b98cc70ba6165206ccc9f190a306c628817501b210ec65e40d980de2d6c1288c3703e61144067819f0552016c03f8bdf14160362077c2c30b9d036663780cf033e0aa402d807f0156036406782a900b601bc0778b5a81b31a3c38086bb08a203620bacc1b033e01fc661843d138601bc5ad844b190a033c02d82a901561a3c38086bb18de0364077c2511d590366154805b0ba217142b18ee6811f18b40478e4101de03a406c8cf319da192c6798c8f18b217f4318863303b103660e7808f01de03a406c8175037e317c2fe86310c6617942b98cff0ba6159c52288bf06a22caa0dfc5fd0c6218cc0df40d9942a06a4037860116ea319468080d900b63dbc269829302be09441908c49036a07cc0f6822f0a321afc37c86f70a0d07662f2857319e2174c2b38b2a839f18c407485bc837f17942b9862d09a6192c2ca8af70b5a2bc20bacc9b192a134c3258c9b189a18b42fe8edb057105b6141891a811f03bc0748a150c0218c41bb808f02da31646478c2300b60d8c06781cf080a33b20b6c08f0c02101431880e906ee03bc03781f116a6313460b82d31936325402d816c811f18c4074837701de28540d4807f00de18b40478b6718b2323c6798c2300b60d8c0678175039e33b40df81d90a2e0e1c35886fd0d221b3c05585b11ee5076621c84d4837f323c61180cf00fe18b45cd81bf031e02fc46588c70a2e16e428c8b1a839f308c67981a900fe18b43178f6f0c9602ac51889c70d1605c438186ad03b2146c6754175991e308c1b1806f16ce017c3188377058e31d411a833901a20a6414a408f8c6203a41bb80ef142a18b404781cf03e209a41fd8c13185605d460c84490a2e0a5c166806f168a0344020805f1856304c2fa85fd0c6617fc2bc8c21096a15b40ac807b1c7a09442358559183e30a4608854d162505d66158c130c5a17f43178579184215b451489bf149205d4521429780b63e840d4807f052d0fee50a81a900fe01bc3168363019e0fec6328b4d1e56112428b83870d621bf43488eed01550fee0678363035201fc316805b07f610fc055868b0e061ab423184d5070e145a26ac05b0c5e02fc13d82811d1d118e0d4807f019e016c21f80ab0d1e1c04372806f1dc22d8a1fdc05b019e0d8c0d4807f00de18b45ba84490a2e0e1c35886fd0d2202ac21d8ce8870f1464068804100be076c09d809708be01ea134ca15035201fc31681bf017e145c28c8269182630ac7d08b7f00b6032414bc0ab0d1e1c043728ee1184109a60d4807f06c6033c14b8b85031e1ca41344297835201fc02d8269031e2e9421f80ab0d1e1db45cb42698c5a16420f8c63101d20ddc077862d03e20a5c1b1826918ca3cac62f84d30eea05b214bc6310c5a18cc6158c2509a6192c2f286a9185109a613481a900fe033c02d8a15087e02ac34787010dca18c41bb816d087e016c7708ce084d3033c02d8a15035201fc6808f6f01560a4c34787010d76094411781f3189107c6037862d16ea2d147218b6d06c6192c51841cf8c620ddc50a806f16a6313460b82d31936016c0b68c95039e07c4645856d1dca3bbc11841f18c5e07c40f9827d052e30ca118c05b0461073e02d81a900fe2e2c06380ab0d1e1c043728ee2837f18cc3178eaf04f505b650a81a900fe18b430084d30c960a4c518832102b221b40e881cf0a1202ac51d86f4811f18c4074837701de0b1c0b6808f02f6017c0df80d1053106fe07480ef0c620ddc0b686330c5e0a7c0df83fb011e18c40748377142a18b422485170a3209a20dfc62d0c5e31fc60a8b8706c6063c46188af119605d4463417b80de18bc5ba8b4f168a164c19c8bda82db2854316862f070e31346338f5f19361d944f781bf0e0a1ae479a8c8a81df03a4319862f01de0b0c13d827f00460804151816d01a63d04458816d81d203bc161816d017a3d120b6c633058618bc13d827f04020a8c011828102f628540d4807f08c605b40378b4d168a3c9402d83631d1d118e0378b5302db03447a040ef835203a407780bb017a173c2b1846318b231d426a81b502da2faa26acc7503f2016c6478c2306c6033c72d446381de118c0da894488c703bc300808f080b06f419043fb98262e4c5c243378c660a7c0378b4f0c4a2d4a047c63101d20ddc1bd83fb066e0ce404784d518be134c2314337811e312a077c0e90c5a03bc19b83919c8217ca19bcc750672316402d806f16ce017c64785ab142a06a431686310c5e0ddc6118363019e271c11a80d100820a5427e84510a2e146419b807b0276076c35787010d763b9c1aec6150c990cde2fe846b06b90a56316862f1372271c31a863119da13fc29889ba846b31d464786330c5e2e9a077c0e90c5a17f4319844b046a39040708337080a0a54077805f00820a4c0af83908be717fc25840ef8c5a39040748a15035201fc0378b4d16da016c33480ee852b0ce40748a15035201fc31686330c5e0a7c2f98295050a032448d8741123a134c2018c5f015607e47b345f380de18b43178e430ce62ce2202c33901c218b4720806f0c6618bc2ff8b53192a017c269829302be094414e8c3312360a1c5c5804101323a1403d8e3d0c4e2ee46438c930932277219bc0e10c5a39042258a15035201bc2fe8633169e319c6258c7900be) (ReplayFast.packedGroup 6 0xe2e30183fb0696014c1c583c88fab1dd426087ab0f8313dc3ddc48507211ca63ba84f90e52117c3c984c10f560efc16947b9877e0bf23bfc13506351dd6082807f00fa066439b476d8b5e166a3b3c2ff06911d9609a84b2841f132c30f420d841a083c304476380fe020c3b0c4ff09b51d0603f80830d951ca63f587058c22187a0ecc4f50c1a0762381c49d0bd2187a380c1d10a451bfe2f3854e8c57150c31546fd890e0d7a37dc48d070d0ba616c82e88df3070403f807d032d1bde165828c8deb04440cc46f387261082378c07f010613c427b87ab0d961eea376c2c3040209e2372c6dd0fa91b86041807d083d1b7604180810da51b6617083728daf01fc03e86d5839a065a369c5370b391b2e24084dc8d93016c3748ef11d323bd400682308ab3020c21f85588d870e041f586bf87ae05ce0b9806a8d7706dc0708298887b016421e8e5902590d6e155836306b51ade01b80cd07e201aa35ac2ab06c60d3c0b7835a8d6305cc03445138a2612341af44e3837203e40c1410189c60402356c1ad024d1aa624684f10a1a0d7a135c28303ea09aa353c6410a611a7e2a486088d330fac2b4806d1d3e08c20bac1750d4208ba34bc64907910dbe1b786428d2b121415c469382aa0462348c5df05e517862f185e10c851a3e29a85528d1b02fc23a468b89f6190a342c4850c4d156e2ad86888cef0bdc19e467589f60e42339c679039d19c601583ca8cdf1b0437583d88c8b191434b466b840608aa135c2a71e3a09aa334c0eb033e199633286888ccf19f403346659d8a049a331c4f903d519261c6838b0c11191e0338ea10951191634d81268be7032401d82890be518c607084748c57150401646298d7a08140964625828612a22fac2331dde0f5a2f9c07d1d9509b603e826c8b63016c5ef459581062f5a2c8c2a917e5158602e866482db016c0b6450b85563dca222c4450a1510f621e8ede82530684094455f83423e32035c05700d5019e02b806680db015c036406980ae01a2117c05b045d023603e808c84d70204135417d80fe05f21ecc05d07b10f5e02e83d687ab01741ea43dd80ba0f721edc05d07b508ce02d8232825b0164096412b80b204aa093c059024d101e0418406811701f4045426f810209ba26ac70109a9157638086f28ab71c0434c45598e063e22256c7030959142636c86fa8a0f1bf437a44ef8dfa1ac2276c7050db913ae38286b4802f19d400b44e98ce2005a273c66f002d13563358016895b198c00b44ab867206a4158835a895303ac02c8eb4894f182c31544a5809e3972231c0e11c950fee306855a869318bc1a443918c1e129a1c3c62d09d10e1631684ea86f718b4276435f8c5a139a03dc05f00f50d2e3068558868f18342b043378c1a157217ec60d0abd0b4e30784ac858f183c25442b98c1e129214bc60f09550a563058628852718bc1a5427d8c5e0d1a134c62d09dd09260378b6a846b01bc5b141fd80de2d120f8c06f16e107662d28642839f033478c417b8b520a720bcc2ab019e0d8c16741778d961b0a0bac1a900b63d5a0b7c6f90dad05b615a81a906723a4c1af86bb0e021b4a06cc6d90de102260448f59011203640b6806f16ce092c0fe416d9d2218040b6824b064105b60378b5b16a63d4c15580831d2201bc5a98f2516822d1402c81ad1e9e2cf4073813d1d4e06ec5b6843d1d49036603780d9048e09245ab415780520f3a074c1bb056503660fe8088811f01bc5ab408980de023c0448b4304962ffa044c08f00de0364044808f1d7618b431980e902ae05b41258245053a32a472083390c5a18bc6418cad09a6246c1418c3482db055c19c80e90112023c75d806f02de05b41218b5682db01bc5a9862d0c6618bc5a4829d02d905be0378e5082af023c75d806f169e092c63540e9811e0924074412f80560f3a074c06f048e2d5a044c089011e01bc06ccb5b0496327a044c63101b20ddc0478ebb00de02245b38c23046a3aec3198f3b048a0a72044c08f01b218c41bb80e902de05d406e8ebb02ae18cc33b8089048a0a7476140ab825e040a044c33903523aec75f85fd049609142b880ab011218cc14f862f193630ac78d891682eb06a431883771d76055c75f863318ce31fc60a843f019e0d8c12285e518fa174c3bf8eac811302242c9891882df05bc0474089811205d460b80c916fd05d606780c7171502ae02e8ca4811302ac34587030d0a05d460b8c331716063c01d8287011105d678d8e8c82df0b142258f6a81d33aec037862d0c5e2d3c5a98b4506f60cdc19c817b06c60b1422889c11372172c5b18401136e2dc42308433136a0f8c5af40d981b2023c15e8063056606f40bc40d9811e01bc06c824916b50366047806f01b209245b340d9811e05bc1248176811f18b41c8808f17f2016c603808301d2300450a8bfd045a18bc5fa81a306c6033c06c8e83181e10fc055868b0e061b247478f73050216b41c2827c81b330045fc80d90876301206cc0cf0346020c0ba85d101b105d606781a300b62f6206cc05b0896172c2e282c30ac63a2a047c0e90c5a023c65f80d91c8205d40e089211986134c64f806f16b617d42fe863302be09440df8cb90abe270c61b8c850c5a18cc637829d050624c42a68cc6837f011c71e40d9811e03a465f8c1b01b20bf46658c85019e067c62882a900b6))) (q (q (ReplayFast.packedGroup 6 0x22e0c980c70115025602f83df016a02b40128019012a125c25d8499098235141e481a706da13e40f581e706621f3a0d3c05f00c234740a08105016a00840b081a70e2e349425b850d03090db65bd805f16c208d41b641138a56247204ac05f020a02d40108bd7012a0614692409580be018468e8141020a2f5c0898d0f16c208d40568019012e02540d384350b520db603084b70c860db42958e4e834f017c0308d1d028204146968161031a1c22089c05f00c234740738b5b1a4a069c322811297af018437884b70a1a1e3c5eac7a7098e1eba089c0390322044a5d4c025003213dc5d44bb58c060a5a5d7c0630ae90236144808c974b167c5144b6796ce11ea5cbc1cd0a45101e2038b7589fa2472293c5271c2e0fcc70c452787de2e5a203c3df16ea101c5d28bb507ca0fa42938baf0a4a3872293cba5176a149c2034bd383f216c25dcc2190621149e1ef83e507d22f1c2938bb8978f2e746684bb987d20fac1f2806f07be190c2188e1e976b101c5d28bb90a4e01bc1ef8525178e337471283f1176a385a5e5c2af1e052f1e5d283f307de101c5dc85250a4e01bc1ef8e1919c62ed63218431817202b421886e308ed1e163fa82cb0f09149e5da85271773388c1f98e26976b0fac1f485271c592ece0d68ea2975f009400c84a3175313e41e44ba5880e24745d083df017202b402f8ba508ee2ea45d783e707da2d845d98d44975f2ea45d78ba107be2e7405680b908ee2ece3718e44975f017c6a683e11a912ea605683df017211dc5d085250a4e017c5b48d4b07be190c6a986e307c6351a5d2c05f174a2ea43e28d4a97532e9402f8ba71a8a0fb46a64ba780be0f841f38d48974b101c48e8ba107be10c45ce8e449743018473d4b9d804a0064307860d07992dee0128019079a16941e4451d9a760f8c69a440796862dec28e878f0f9e017c3d384c1173a101c3e2cd4707c6354a203c51d0f1e1f3c3d384c100be2e746a88b7b07be009400c83c90832017c2128d4f00c6017c6988d53080e15a43e24b9d8a3a1e3c3e787a709822dec5cdc3eb0c412e5e1f88e24972713ec34a4b7b8a3a1e3c3e78b430f4e13045bd4b8b8bd60c325bacb7517152e4627d82d29717017c6898dab07e636a25bacb75170f0fac1f48dae96eb017c5ba83e71a2d2dd602f8d148a3b1e3c5ba851c970b14fc1fd4b838c0612d25bfc5590cf12df61ef80b9015a0f941f48e1f1c5a11d420c8425080e38aa5bdcb391c452dd626384bb16861eba5b8c65d1495101e1c0843b017202d42b1851709a2101c1ee4b6d89f61eea5b5cb6b07e60fa47034b6b9c0a0fac7044b678bc209722adc1930ab51ca624284fb0e512d8e308864c8dc7009400c85a10b3e0f2a203c6e3080d2d7e1c0840696b702d4010818496af120424d4b5396a6342c0c88d2296a7064c0c68d088ab7022c2ad81128d7f005400386be969f167c1a54b4d874613b433d4b498b4e190a5a2cf9505a12ce605c80b500c22ce25a1c0611683121425a4b3d8c2a16cc3264b398a2e123425a46298c5208c2598c0b9015a11ec2d084748f1f0ca457d47278f1e1c3c0e8876e8e171c9c3854b2780c6018417f83209637169c1a34afb80c6018418f435b83460d6a57bcea1025515862b0823095e707cc068c2b70461010602080d100f52bc6269817c95d7123c1c7860894a706b40964a4f923a1162472c1c706cd1cbe397874f100e0434472474f8212044442d472f904e2294085897a8e171c2438981110e151c9e3a78727021a1cba3a7c10b02121d3a525c62f0c85291624286089487197c3214a3b8a6e153a518c5510bce1872515c5ed0b2d28a629f834a942b021c2114a118b5a14e42cb4a0b87560ef401641578036055a502c04d0139097e03c825e93ff01e40b349f58b3e190a4f7c07907ed27b60e0819493d736640c78d5c93d312f438149dd8802165a4ebc4010b39272e01886c388761b0a4e3c53f0c1126de4db8dc4938713fc26c49c1891a0dea4dfc2c90bb126ee240849c936f362c0c78dd2936b099419e443f887e0e042b683dc928b15b41ed494181be06dc0604933808a01ea498c58b0b0e2a22490c5810b0a15f4540491d80c212da48dc5370aa5246630185748d630b2c1b241478d620f5206ccd6f028e355a00bc0d9002d245e1418f209207013c08f40eb81ce03ac6ac48cf80b23a92465c0530059231e0fa82871e41230632b8e66917f15143044177854e0b3c0bb8f209163110c2b283d6915f166444ec26104f9225e2f3864c8fcf0bfc13e47c783c60dd23d5c5350aa11dee27b86428e6f13dc15c412381e6060a08ec12300360472372c5af0c9d196637287e70f56195c3e3873700fe01f432c81968e3b035c23c46598dca1f9c36b81c90ef61c7432c83311c99225632a86428fd701f404087e384320a3a1e8c5ef0aa50f1e1e3801f07a1026606b80988fab0ccc72647ab8dca399c3f346f189e6121c1c846e58fc61bc4372479b890e0a5a1a0c35106811e4e03e80810ded1ca61df82968de31ca43c987eb0c221bc43e384c70c3d1dd632e82ed0bc91ca637887c70eea1fac308861f097a1eac37cc3b90de7121416346f18e6e1ca43ea86f10df21c743cd87750fd6184437982d30f5621b6262861e8de7020c03e86f28df31be43ba807902d30c9c0b447d58fd618443c987d50c3d) (ReplayFast.packedGroup 6 0x36943258da2923317bc18648bb921a044456f48038b663a02400c21306211fae088830c8fc314cc2ce47d782220c423e2c1cd0f570d441b347a5844a0d1a3cfc8d70b0e23523cec4bb097a2a0a3ccc22505451e3601c878c8eaf07340ca4753858617923a6c4e309651d1624e87358be20c3238ac2c30b951c4625d84bd12dd1c2e25e84bf105d10f62be809482eb06bc21e408d856a05d201dc03b011906ae0d58af08e13183c52247078886251235fc57d1261142e067850a888b06c422240e78376039a356c57b0f5515e603f8083180e30140408bfb1d762fe45c78c0f0bfa15e2080c1bb020109de16082768ce7104c208848707120a5a334c56d08f913762f684dc8ccf111c20846658c0e0d32331c451058603022eec279057609622bcc56d0af219620a3c5dd028d177e08283108bbb1b8404180810bba167c2d2879d0f3e1db43d245dd8bba1e642d087db0fae020c040876d0fc117763f585df0b521772322c2ff0631177e36e87448bbb1b743ce41478dc21d342d287570dba1d4a001c8bb0006003c0a345c78c0a15d22e2c1431f2d1586066847c8ab70df41ec4559850605e228ec44f0586172223ec6bf0ac110d62c3858113f910c61cf891a885f200c40084c11015101e27b839086db16242c1858d16290dae1988a8d0b5a2a4a198c5b30b5e2a1a124c8510b02213211ac96714c20444468422f8af616242c38a8a840f2a0c4908a7c83df1a8409541cf83e60ad4117411b808603c40a9811a82c3121c1c341498376048a0a0c547005904fe103847c8227083413f40e7889a139428b40d18b8a02fc2e340958c261872047c56d01a100e603080950072023c1f483eb1b79023e030805f1a3e0f9c690408b89f60a5a037c1050f8100f60d081ce807300e4203803d027e02541f283e9020a018402f808b02c22dd403787c10a1a1c4c5ab8714811710d401c406f812a0fac1f48e2c80732dd404a808b007a101c09f8039020a018402f878f0e4605843c783df07d20f945e383eb00de02e4056806308ea2cc423d808f0c8637d45be85dd0fca15b4717408f864a0db2045c095007a0fa45cd403d880e00f404a8105011610d41ef80b9015a11d45b6878f17aa12ec26087ce8117050408283df00c2017c0b084b71742023c2868ba7173a05245ad808a811f1c5c3c784c70e45022e02f8b530e11015648c84b4807b101c0738095020a0f7c030805f011e044c69781610342015421d81271a9e2d0c34e855b0e261a1c6a38399007a1c4404584291a210156047805f080e0414030811302c234bc01c80550129073e06788ce80ab1c1c0d0805f16d2092407383df00aa07bc75280c7039e34420f7c06300be34c415482b71a6635542ef8d530e3e0ca42c68722822700e421a81ef064a044a0f7c0ad086a07ba0e7c1490f89023e02f8407016a02b409d813d1a5e023c0e7843503d9073e08281130a5a0b4c1b54113816a02b40f3408f80be101c09e8d2f027602d405681e707be2ea402f8407020a04f4697808f0f762dea047c05f16d2092408986428073101c02f8039011e04fc0a08d38811f0254030805f1a360fa46da403980be2dac04a851d00be2dac0318b55011e0f7c05c80ad039e10bc5b381cf0832101c02f8b6b07be023c5aa81491a1a00e40308d1b01ce10d469581a10cca022a0e7c407020a0f7c05c80ad004a006423a87c10791052621880b9015a10cc23a84770cb62ea43214095812a2dac0a48095080e08d40e78dfd07e637fa0e7c407012a1564073813f00c60cc41f98df3039e19e434d86ad1c250cc609f83308ab7009400c8425081e1bc41e4455980c236e41f98dba8a5f06bc093452785960da221ac52912390dae0f1870a8663033403180611b7237c470882a9176508d61b5833104690dae1ef84310a4d08d608283df017202b40128019046a149c23a83c9079614b41c88603049a0fea11ac36b06da017c11a83df017202b429785e108f50db605a80ad0cc50cc61ef8b9d0ce5069e1f88ccc829302540a48de307e637820a4c3310342018404a84070292017c082836d034e0584384436d80c20524065803307be02e40568475083236ec1f88db700ce10cc33d8d770d0e022a198c095080e0524065803307be02e405a80ad00420cc423a8b3108f61064322836d086a156427a842f030a156c1f886670d12022c6c946678292032c01986668ab701846c78db71b8e19a4045455988320524065803300be08d402a86430bc217742ad83f100ce19e433d8687011636246ca8d8f055210942ac8d908ab705240198d931bfe022c7ae81ce886b0f7c030860d173a2f9c6668b9501ce064c2ad839d0e690db605c80ad07be11ec5988475086610a421a836d0ce733341f88ce286db0524065803300be08d402a86430bc217741b682b70ce60fc470a8b7f00cd19ce15b8149019601547108dff0ab219ca322c0b9015a0f7c23a8095080e018c3228d85086637bc1f88df28c8b01840318db101ce02e40568475083200cc04586891d8a04a21b6ce1b07e238a2198c095080e052406580330662199c35743318a32025420381490196075c0d3c407012a069c0c983df066210c46c783f11b250cc65ca805f046a391448e41a7831a02d405680210032025c2198429034e1aa40c241a79b8e0fbc6e4409580be101c69b80951a95)) (q (ReplayFast.packedGroup 6 0x393e084830c9c9b01e409a81649c9704dc5c14e47826e12d2722c1370639390e7ad831a9c83297c59843c38b3e0f0c68e4e3d8a820ec41a54e2f868e0fec2a083c89c5b167c715c3c51a3938a6120824d1c39389e302831a9c4b04d425a4e238476173a710c53f1829387e193877e9c3b181418c4e1b84fe1a36058868c9c33104c04442d985420a8c16c827e9247099449146fb8a1a1bea70bc5eb067d385614186769c27167c1fd4e0986a20cfa703c2bb04f538165ce84109a9f02bc6a744759a2211d26ffc265051527264e489cd0982277a4e4c4bd139137be6f7891493b327640444dfd80c200b268bcd17129937d6248810288eb11d42f24df394be18224e4c4c7139137c6512835113cd03f618e80fd0c1137be4ac82651355345e5998265142d297e1808a5e9a2302c405985ce88eb112c23a4a5f860600b2424c849108e132c52f4849898a12f442444c99a2e34442648ac69bc712441818608880b101428b400380ba000a6e9c351067937261a888029a27144425cc1390971129e30e8e7d1a250cbe19784a693ff39f44d64927826a0c9c4ff4811924e13042628810924f249c26688129b8f15f42c389a29b8b250c10c89a49b7b26bc2c4896e8aff15fc5944467873e119a6ddc2130aa5119e1ce8a5c88ab119c22a80c09b7314e42cc4db7948221046dac611041d36c6265885a85e319741788378828318242a281409933151c64c4daf80f2096a6d5c3ad052d368e66c89929b430c8c624c65d1891365610c8311061604142f78d77052d364e11f8d918a8a15d26c7c4ff10d51c0626587009b1704fc12c4c5989fa1942183c3070691225e2d784ff112e31626c2c4bf021a1d1262cc9c318b216626bbc3930aa535562d78d5297172e2c3284d538a6e16626a8c049023d13262648a669a9f02f423a4d4d81c207b405e84789a9312fc6a44d4b891e18226a4c1d10a3d351e16585d69a8b10046104d3b821a0c3269cc63906f134de24686089a6b11342084c99847215d236dc135193112b62628702874712b436d83a29a630c943bf4d2f8b3e2e12696c4fd16c534962cf83469a4712042364d21803a00ac1e44d1f808e096226ec40109b9271e30689c6938712044e14d1d844e0d1a68bcd171a21346e25e84c1098a212268bc4bf098629e268acac90996218a689c613134d1c46388896f132612ec4c147119a261c4426389629a27259426089789a2321d442884bb10c11c3e01c870e9a1f02142114d0d8996131c4104d098a7216b42cc4d058aea15c411e85ca9a0316344b44cff935216344b54cfb869233de182830700591e163c2874699e7335c21b4c9985fe32641904cf18b5e2d8a676c401083922be29c85b7115d31661308c5899d708fc29f8572937f26fc1bb4c6598ca0c2a674c10510012f1e2d28bc699cb17bc1854ce18b5e165c2f3864e986b30d43f34645847e0ca43224cdf8596313266dc4990c413366194829499a70b2c6214ccf859616cc2ec4ccb85961762663c53f066d30f661e87e699870a241884cc18712105265fc641057132f62d2834a997313fc3284cb5820a1eea658c1c9032932b62d08894995308642ef86f0994b168c5254c9f8a860d2a64dc5470c11326609f827c992b05ac7324b718c1e168427d8b70992713ec647c3bf0d29322e31782ff0e11321e2a1821f07f5321624384f30571320e5c5861e9853167c6144c7f810e1b5263ec32718cd31e61c4866698ef13cc2438053009e0a5a63ac48709612e762cf8b9c948b09e42a18a4487a30f441854c7380a60f32638c6130c3d31be2db835c98d705ac3b34c67847e1912632c2f504f91c0e086870298bf084c0428261054131762408111073e127a62cc16b0525315e13c827c97c330145f04c53821620c2628c5f70ae131361b4829103260c42625c5f9096131261768372988707341b44c4184321f5a61ec13f0c8930d609f8c34974f2e9c1874c3782d60d3261ac3230c8930ce73389aa83170bbc0c54c2d84c21f9a615c23f081130a65ce8666984b16ac5ef4c2383c614c2610c5390b6e165a60fc5ab0ee9306e2fc86429833041438147538ea609e2210c0870841305e0258096982b08fc2ba4c13873e30460888734981f05ac37a4c0d8e0a26b23f0c7e105f9302e08889e8892b12540c08386980f021415147358e6a127a602c48d0961300e112829c980301fc03e86f488f7111c23d4bff890a12c25f9c4fb17e52ff62c3858b12d92fee5fc8a73099a21ba5fcc4c70996212a5fbc323063d2fd6079811897e70efc15c4bf180721e5a3b7c0390edd2fb6082824e97d700a400f811e97d318444364be78c16195c3214be585920da25f0c4b1091e335a49ec10d12792f7e11f857697bb1844260861e97b7044412744dd89ba16725cec38f17391d4e15d875297b3160430e4bd7892200b25eac5811cf92f1e1da8a2897670c6c0dcc1b901f206125d4c39314512e9e2f8849c973b0e241a544b7826a12da5cdcb8b0c392e3e0b5875696ff05ac1a44b7d82222dee0e6819a96eb180c2584b6b8a6a15ec2a74b678902127a3ccc2e10f312d6e2d785b715112d4e2d785b715a92036088810d10192cc6248860895e32c3427f8af4912b182c44a4a8786a2280a522c20105f927f617082a286630cc4547494582221272498c3c3124308a417e491b9b42) (ReplayFast.packedGroup 6 0x277629c89dc9d0f08fc12e4e85810e099437b4e6f89fa3afa72cc0870222066a6f8c1c7032936fe0848c828f33169c3cc4d9987721a526cbc1190f8135ee2d1865b199b0b942f24cbb84260a6a4f5c9eb1b2d32de6bd8dbf03223662627cd5d0a9a35a25dac48d04d12d6611f82e50b46095c12c832700820a8a44ac5a31129293e27d83bf176a1ee2490c02d030233ea46ac5a7078a2482466c2a101aa025a3cec54304421ee2397c2fb020e0c32214c429130511de6e389970b02266a214c39f12e9025621480d7088e11da03bc79d00ee1834307872f012a233477d88d502123bb421e88e691ab3bec77684a6812b1e74307860d0e5e2354776879d149e044477d80770c1e044404a885c949f183c306872f0c16202c776843d1011283652780c091ab182c4178eed087a20a2466c60b098a043408588aa8f3b0c9c3ce484787de33523cec077195d1a6621583ce885f0fdc11ac0d708661aca0b4c5110a61053647c8111158d052e539879d14c101de082814d029608d403b80e102d108d611a8ee3020a10bc0998a0d196d10be77085fb0c6e18f434c80c08297053446a860f16b221240a688d516b2183c0a58499108e258c08488cc8297053446a8b59046a18343078465078e328421784c50296298460e857d189e298a217c14d11aa183c5ac860b1042211c088842e989f3b842fb86370c7a283472c8e850bc92d66306860f0982313a46ac2350c1a182c30788d507ce0fcc1f68b59099211941e38ccc96b32d645b04cb7864e058a5acc5f9096a056465148d58c16183c5ac8a668d330b742f282c5081108d630582350d3223545acc96f0222235a46ac2350d32183430588d5133a044447f48d58d32182c2c489af0222243234cc60d0c16183c34c42358c1a183c11a8b590b16163456642358c1a183c260823517fa161c08888d496c716ac5b14c6d898a213c2c3884a989f13342c5885a96b31834307899394c2161c5324699959e2b7c2c48a66829b18343058eeb1dda36c40a6835d1dbe3b621aec60d0c16183c773414d9cde0a947768db10bf618dc305860f0c7a11ac16e85e50b560b0c162827d189613f4777814d06ba1a645718e871be11a6630584bf021a264a1aec60b110a0d74448414d989e31b40fc8cb7037e32ec5ac814d00661a62777c60d0c16183c24c8983159e279c2a68f28941b17e45064a4f8a1e293a6d8c60d1b621314780846b1dde21e4781c58110f53c0626284bd1dee15f44374db18c1a183c772846b1dfe15f46d88abe9dff2b04265885c9dbf3b7c4ce857b135d3bf6417821910f93bee305860f1306218408488e89def12f426288709de723a408688aa9ddf3b942c3857d1ddd21ce25e84c510e53b9e5678adf0af62b5a76fc60d0c163b64086888d0af621f2737c5f9096212d40de8eed1dc21834305860f1dc639bc22c872f1dce3b7c40588e9097e23e2773c57d1dca3b9c777c4c511053bb62fb8c149dd70414726c3271c993b9e306860b0c1e16042c3858e9dcb18343078ee50b02161c5654ee58c1a183c566857d15a93b8e2fc844909613b862fc806109693b7e305860f1dbe15ec56f8111135d3b7e305860f15ae04444d24edd920e15ec4864edb85ba08ec12e4ed98c16221408689a49cb3170c72c47b585921ed20a4c14906bd28c610c8a308ce300743384ed7844a3b562d383fa9c8339040164ed383760d22768c2f9061917ce1b182ab0be53b3e2c388fa9d9712147124ec38c1e18b427986429d8327641c480888d2712143dd869305713afe24287649d7b1f0427b8ebb80a20ae275cc5af0b3139762d38e5c9d6f16941a340998092026275ac0f301ee0e1a757c2c31cb13ab615a82328ab73bbc2ad45f58ad20ad42fa4ea7993236440164669888619a25a6c03706fe106c5a68db3818a01aa699c32306e113be27786ce9a3334640a781431b65346668c81451a653a9601381188d2703c402886929d4313440c24e9f870210ec1eb4e9d810e206a74dc01b1d3505de0fa828302ed3a6e01483ca8ad706842b58126827b04f46b24af38b4e0d2a556c0431559047e021811e8b1f2bfc56584bd162914262b38af30d8214242c74e958d920f5c749c00f0b6300542d847758b3e1dd2748c32d05c20dcc745c63905393a2602082548b6b168c14e45018b6a14043264167826a059a743c32306312d160668b4500d504be029812f045539be25884b5037a39ba742c2dd05de091c06085c10ae50e3e301838706f60e3c69a4e818c0e12ca40ace81102a12f44094e83925e24e425f881a9d03132c262892c9cff08fc12b4d1184c219da49ec2ed0cba34bc2f283470896173c68882c504ae0964196804707ea01ea3e7c49109691ed629b8e7f0aa11c76214871c8ac30aa42b044e786fe00fc27346ef80ae1bba3d3c43b07020f523a8c1af0259058627981608e2f033403540fd85ee0cfa011c32d02cd00663c787cf1742018c030801900462e0c25a8b430bf2181c24687a701fa1ed41938717127a1d4218ec605063939fe6a9821304c20a7273dc5a30cba0b9c2f249318b5224c23d2c5a70f491ee62d287b88077032401d46fb89e21bea73cc6570fa937f632f87c68d6b068c35a40fd81fa0c746a58dfc9ccb3bbc1194cc399860da272ec225170908f611e85729cb70d2c6438a0a9cb303847a04e5185ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39404f86471ac60afc15d812d1aea3584351856d015d016602d8d5702b203941618d671ac206b419d400d8ada00346b3400380060b046b0808102b20af46b1864700b6355c02c8d67035a3bd476280e501fe356c4678129027a092c68340ff8022341c00182bd1ac6191c02d8d571ace06b41608d610102056407280d9119d000e0078d7101f6016c6ab8021000e1aec2248d5b0182068406e8d070286003c6b881771ab235ac02d8d5702b20394467800301060f946b68d6909ca103a07dc021000e030c14c400f801e016c0bb8d5901fe0c6a007cd6b01ca016c6ab87510d4a1bac07d8d5f035e056412381751ac60f54323800f0cd905d61258d7307d6341a07dc1f91ac635ac10d8d750ada05d402d8d5701ca0aec6b080fb0ea105d60ba81ee843707e46b1805b1aae06bc0ac80e5057e086c33681b582ee356401480270102020c6b081b51ad908ce2b681a883f3191c0f7c05b1aae06bc6b58159039f3c040d441b5889e09fc0c0841683531b2474983dc82eb35ac02d8d5701ca008400380c3018211242238d7102ea35b20bbc16b00b60c0c6fa40fb8d422f2a076c55b1abd016e6b580fb01da35d41628d5f058635840fc815900b63c04118405b81f603b46ba82c51abe016c07c8d591ace0b0c6b08339057e358c32381a9017e01fc0ac80e500521ae47988eb1056a3bd2076c1770d7203ec0768d63057a357c15d8d6103f224420bbc0f91ab203ec0768d631ace0aec6b08339057a357c0fc81a9017e056407280291e0a3ac4137817d0b260aba076cd6b02ee341c02b80f91ab203ec6b38647035202c403f8159000e110c1a786d1036a0d841b18d5b01da35920dac6470a1235ca0bbc0f91ab203ec0da8d5f1ace0b046b083391ace00446ad83630c8e05dc1228d5c836b073c02d8647035203e46ac807f02b20d3c3688d67036a341c0088d5b0a16174c6b941b58352016c07c8d5900fe056477a8d6b1e0e3b7a0d4c0f91ab206a46b340fb9ace03e46ac80fb01ca009c0f782330d56094c228844f1ae235b40d583390369094e11986ab03de086c07c8d591dda357c07d802704a6158c6b581b503520564072802906722f4c15ac17d08760abe26884171ad9094e2e781ee846703ec0f780f91ab206a403f81591dda357c02d821b07fe0084003843901822bdc6b886cf0d7a009c07082b31ab6358c1b182d50ba217242b18bcb0369086e01080071e8d07be07c8d591dda357c01080071aea07bc06180c10892111c6b58d711ada134c10d41b5836a358210dc43f0a0e11120f7cd7501f235640d48eed1abe016c03f8159039e3bd47788d6b0ada16c41ee41cf888635aa0dac34904fd05660ac855b1ac606761558d6682b300846af82b71aea001c22582ae829f06c46b3408f9abe07cc6b5808f0d821bac221856d150e0f6a065c2bf1e8101a6065814f00d102be74c8bca800f02bc6b1800704a6341a057cd73000e341c0088d5b0bea357c0ce82a9019e02bc1ef83f51ad635a42b4837d1d2a19bc11940af800e341c2fa8d5f015e05646b38d6504a2073c6ae4159827606746b2815903de355a057c0af0bea357c1548d73000e341c05d81bf00f624cc627801d005e35740f9808d04621ae4275821b05020a0c13c8d60811b15a46b540079ae617d46af82b50196356c0da81b31aae35646b38ecd0952023410280070cfe18a215ac5c50bea357c0ce8d6b0ad20fac74a82b51acd171605185c51ae22bde2208d6a8b8b17d46af819d037a06dc6ab85c51acd08ce05485f51abe15a411945c58b8a356a2facaf71d9a17d2323c0cf019a356c0088d068a130ab428445f599ce17d2314c06d07d635aa2facd5d0bea18a2254c1b50366355c2548d588beb057c6838035019a359418a8d731aae191c2fa8ee11ab1141e28386e69d9b35bc06c814f036a356a57bc15f1a0d18a62ad8d628beb156c2fa8d751a0e032c6b3819d017a02ec6b182ab06c63b3436882d50ba2172a2facd070196359c2ad8d630ba6142c3668ce70cfa3e3c6ae455b848e3592284c5d305a90046008815f84963592008cd6f0022357c6b9805f02be35a41f68d6b06fa14246b082c31ace1aec6b884410be914266af8d731ad615a40af8d6907da156c5e540118022057e0af81be802335cc6af8d751ad214246b783ed1d060042284cd730ba63bea008cd5d189e1422006c1ad00b2003477a866d1e620042006c00b001a18a2033c03515ee019a786ce831ab9004e0098015024e1a8411846e98dce1ba41028e99024e004600882309e0f0fa46b74c2f866a060a157c2a9055e358c6178d60919719244654f018ad235ca0afc15f1ac93bee6b1825384a63592777c28305a13bb618a8d649dc306cc6ad4bd381022f4a76fc56d08863bc479883d7002a023a63cc42518f13a0e1288d649a3703647514ce784863592543cd6f07ce35ca488c08f1ad5132626488499092346c26684c710b1226626284cb157d224e5438a3e902b2894464811112c1204e40a8e82901f203443147fd8ffa203c44c810d1125203e084810b12211ff640987fd0222203a631cd0319c615b46304c5580a60f3a34cc04d0c1a183c34c4c5380a2048234cc3890d31239e20d826c915b22b42b3856919cd22b6631856518a9138640488e7021a229a0c3c1bb09c2061a406c80d18a622b276cc1d10f55) (ReplayFast.packedGroup 6 0x36644b541759a0a112c2b841738b46244c2d089730c8226b40ba89910e0a12f44bf8695072605ca0c1c4f71845027e307809e82fb05f4286898682fb11944b9846b12d6060c4bf839902fa2d5a0cec3931429060e30785250a1a14443e08485135a0ae41c988c1135611944b9898702fa14a422e852502ea13f432d8755115202a450a8913194a0ba44ab81711812370c6e08e7114860d8c4af417d88d625ac23289730a4a23044d5817509fa196c260897f0a1a12143078987135a0ae44548393142a244c652895702e208b47388a4306a2257a0bbc3bf174905d62cf89990b46244c2d0897308d625ac1cd8173942a22a20b7c32f1355057e2d382e11805008632e802082b304440ca414f829e2ca42db8b2e829f16bc2d98b2482932cb459a85ad1665050e0438290827b13ec15c412d81023ce2095c4870a1a12c2094c2ff0efd049e73887050a360d9a07fcce50aa103ee2db8db881f316242c38a9881e7015c2a48e63003a0462077c655199903b61da8eb681d70a241428de881d31384074810b022220a2074c85d021225f2073c1730f4d039611b8e7481bf099468440d981de09f2065c5a31d8502be0a489c0815303cc0c240a781e606cc0c240a581a6025e0248096800b00141b680a50b16161458940a586da2c742a5836d0afd028e32a87d48143168432d8e36813f196c3bd408f8ece03e47a8408d9cb6321c3158a0b1a39022e1e0808a80db04d411f8327063d019e2c5862080b715142b84059899a188202bc029003e046201ecef71dfd009631c837280430b9c1b94015934216044d4401385ee086449182650fc60644187401187662e42007c63b0c7216fc21b400d819e01b2005c1930be5002615f8690800b081c35f822f1529000e00580ed1aca000c0048d570022341c0068d5b02860014061800f1aba3e3c33c869b014a04aa007c003055209346b1400d800a037c005cd63033a000e001800b1abe029c0048d57000a030c0088d1b1a0d002e05380091aae001406180111a0e339c6ae80e11ab6050c033400780fe0662001cd67000a000c0718d628007003403f8d59001600246ab81ad000a00446838003000e03846ad8143024e1a8c0b7805a801b00246ab81ad000a030c0088d0700ae3bd476280091aae001406180111a0e015c001800701c2038c6ad8d630c4a1ad46178d58801300140718d6b1ac63bb46af82a9001219e47558eb3150e3c04118801507b100260088d071ac63bb46af8005018602b40018b7916ee00346b884af1ade0fa402c806b1aba00dc0048203119635a2006c2a9000a110400681a501c2356a006c0050186073a004c3131ac900166b58009014e0012004c0111a0e003c32380131abe0aa4780808f1ae500160028061001a10ec0048d6c801b003c0098d5f0552191c0e740098022341c0038ec71e0e003c0098d5f0552004468386470cd235d46b982c30ad235845e586c11d661bac33c83d900121c5a002c00f0026357c0088d071aae00342b18d7307d6359c75686bd1d66081433c8a53000a1c5a006c00f0026357c1548647001a35d42218232801b355c00780131abe0aa40088d070c8e001c6b9856907d619642b085950b2235b46b8800d004235845e58eb30cf203647c840219d5e1474012879108c234d2009c021058235841628d75001e191c0088d071ae6174c6738d5d04d6004c2c986cd1ada19f463c86b71ad1008603180071d8e35b46b58063000e008414c8d708043018c6b9800f0022341c00380c1089635d42b282ad029e1652009c2a71ddd003e6b18d7301da02340088d07001e018403180131abe35ac1f58d65049a35740f9803500d619e47558eb3046202a41ed400f81da003c6ba80111a0e001c15b8021018200f46b58443011d008615b80111a0e02fc21c80211ad6023e1f5847c804300446838e650041003e003800e80db0ab477a401180223bea02dc05b0305004606e80111ab6017c0038d6b00da023c6ba844b01820b141618d5f1ac2359c5e58f310d9a1564786408f9d0635740af808e80db03746b9805f000e15a42b28d5f1aea0b147a0405b866a0d6a02cc035018601aa009c0d91aae191c6b1800700ca00f46b583eb0146027c05080591ae20acc0318d5f0ad2004c37483d680b303646ab8065007a35ac1f580a300b200841ed80630ad2357a02cc3eb0dce1bac10286830a5e0014036403d9a0e191c6b182bf057a0aec6ba8d5f1ac2159c5e586c10dd635ac1f587068043001c06186471ac6032c6ba80c11ad6111c01083811ad900861f588b0801f038c065400d9ab6341c0a180a3014e02a400680631d46357a006c007001a0afc159400d9ab6341c6b181430146029c2af8d5f1ace0d8c00685190ad6076c6b780050d5e19f46b58b8700d100366ad83631a0e00340538439000e2de45bb8517001e134424680eb1ab23db4104869d0d463ac40b7817d09560cd413f8d60801f039c6b6843b1ad50036162855f1abd000e0148d6b02ee35640018439088210ec6b88d6d09ca105a001c1771ab2016c6ab815901ca0084003800f1ae200340018d75036a114406080e101d203746ad8d631a0e050c01e40039ad6000c6af856d001e35c400680fb00b6355c0ac80210352068435d8d5a801b000c6af8d6b00b6355c0ac80af00b200346ba40af8006357c6b5805b1aae)) (q (ReplayFast.packedGroup 6 0x66a30dc1090996320a2ffce5112cd068624281a08beb3ad410345f3985a354a2ebc2d705c603022e7c0b11c91172e2c3884f099629da1dac3b513a5079617581e48a0f035404d40198032141a2e2c0190cc5142e00c850a8a8b00642a244e180321382257c019095d0aa600c82a8843b006410e42e980320ba20c5c0190315050600c81408b6300644654595803228322c8c0191be515fe00c89208ae7006431541e5803207922b5c0191d4d023600c808c88ab006422a45678032297a178c01905e1158600c8cf68abf006467d455b80322f022aac0191281154600c86ba81830064060445980321162016c019005914d600c8e3488cf31ac736443d85fe387a07fc21901fd0ed64e7858713a107b624c830c81df1ed42eb40b98dfe187205bc5a301dd02d631d8e66815b299c2338a82814b0cb41b8406384c20a32030c3ad027901560528119023a03dc31340198032018c0308bf6807313cc3cd401980c6018402a80390fd200643c787050fc9017e1fc86a88033157c38d8b430f52131425f87e51182006201cc78f016a10f42af80390aa202dc056806100be1e5c39187dd03da02e40e8801908d60bcc3c28d1883db017c2b1806303da0964109875b1e522c9c3b541ed85920b943fa855b0bb502e63ee853500be154403180b917ca096205cc7dd00be00e43cb83f7072636ea05ac43d0aa202e4056806100be15541fb83b5016a11e40f6856117063b5c3fc8ccf0e8d15862aa80b500be0fdc1da80ad0172230423c41ed91821fd205ac55500be0fdc1dc843d08d6188c05a855f015a07b400c855100c61c8c3d781d1097e159a2aac43d0f1e2fc221ec613087a15545ec85608aab10f4309855f00be187c2b583f70aaa11ac00c84cb0e320ee4389456b8c26187c2af870f0ad613142b984050f1915ce5d086e30f1a027c2b5c55f007202d4056806300321c9c0f684cb0acf37346f085691bcd15862af803900be1c7c3ca87d907ee0ee443687ac8abf0c9c57d455b8b0e15ec3f24555897a11ac00c45518f121544030891d170613f45d78b3d0ef115463c08551167224722a8c46b0edd151622b8baa8a5f0c0c70f418d831a27aa0c9ce770539063665b8193031a35e228ec65f0a61145e04380028a1712d45c185ff0c0e1382284c4f705a5141e71a829689d70e7c21144e19a963902257c2e9058d0aa625a848f17ad000615480cd00022d12255c60f0d1512a610c8f2889431234259447d965a2cd42bd8b2088a3250c4a5857b127d05260a78148889f05ac1bd8161089a19ca222cbf30c061ee2055c3030155110e0428cba887f00ec7648ef8825b0a9c067812c846b08941728d25046a0a8a21cc5d306c9105e406880f11d604244c2422397da1f02090c029003e0482081c1370205087610e82230059103e72f8c5286fb103c1be881e881f0424085894e880b121439b43ff87fe3bcc085810913050ffe430880b022220ba1fac9e50b02278a1eec3510ca217ac70443db97fa36f21ecc39909761284291819308450f5e17b8d3a87ab2c3c25f8ade87670c4c25a437d86fa22cc08687fe86fb0444084883286f31bc42468ecb096a03c4103436d831a1eaa1aec2251a490d6e1a880fc869f25544f089f71172302c501433b8bf618043038112861f18143008607041a39dc0ea857285d3045408b802c811f0c0c04742d9819a3e4216ac59f12790ade21d8b5e8307197c0c140cb8cba032a004c0e300110ad627d8daa82a7054c55642b39dca0d72157c0311b650a66223871c8523113c38a426f89e61bf2135c4851d79094e1008e1a8467168c16c423188a21012116c0cd0d85086e3168d3684130c0464d4207823204740288c8483df139472b41a18c3a179c2f5854f061a0e4c08282c6802b00544c889ad034213fc4c3848d19b226ac0f784b0834333640d089aa840b16ac67541f9839a394a0f9c60d13e907be27e81a1935a18440f7882b0342188c4d58c0d002a264425e8ecb12fd07be0d08015132226b46da8623135506864d481a1134226b4612864c83432cf44d64015802a06820edc31b039f06e41a4417d8ece0bfc5d9416f82e2136200ac9ad02fa26a40b784fd1cfa00542c3899916c633aa0d7c4510b95069629f87b882df05f40b78657135626a432f895f035e0b2c48989ff135200542c381a4835f05bc32f895f06ca05f40b789ad0cae26ac32f895f06a2255c17f81af1152071c73e882b185600520d7c16f0cbe0da44af4173838e1eaa0b7c1cf12be05bc0d781cf12be22a40b989ad17fe1844415897f098a186a0b9c17d13520cbc4d58cff002a161c4cc8bc71cba25cc4898a1502e62ea20e7c17d039e076c61989a9002a161c4cc8e5d0a4e244a0edc9ad1cce39f44d541cf835e20ac0e388a8836b16cc2ea41af839e257c0da8531038206bc1b341cf984606d632084f709f225fc4548973036a257c0f1832d06f20b241708913028628541098393073e0d1c4cc41b582fa26a44d681af100601b44d041af82fa26a44d683511cf2255c4d58bd518fa26820d6c60d1691069672e899882fb06b44d581a5105611ac4b5817d181a130475f897e835b0694051882a8353168c52141a588d625ac46089ab099a30320d0c8c1135505d60b586fa82e7303432081a1105627bc0b98555135226b40ba8bd51341068626284cd12fe) (ReplayFast.packedGroup 6 0x1134022851b13f228d4585887106a2239447b451b896e15f422680450a36221c3808a488a3715f402285110e0a132c41c835106ce146c73845118afa11340228db5108512de03a8327096e12e603c8edb01f301e419380f8896f01142be858b14ea2a3425b8db5109912de022857d0b1629d438284bd1d96298a22dc4f10c8511366d0807487b7058422680af890e13cc05743b58b8215c21a7c60f0c1218d41c8432182e211b218bc07100590c2622d866e836f09cc14e416d89f605b41c882b9075a0ba20b6c4fb091214d417483c105a502a62b784b502720c5c10d8f3c80e33aec1c8404580ea08fc6c8807106460bb412b8e87008a1a6a038c4b900e202a438283da815312e4038806d015234342e540a980e212e403a806d047e3644054834f096d02a626284c1104101c611f857700ea02a425c806d047e36442d581b71a5a01d405485c30b8208fc0388321027211c40604071847e36442b380711d0102a611f8577015212e403688490b5605b46968bfe82db0ed42658308815305b425c870501510f2e320863b0bc901c6189807082db01d40b6806d097208fc6c88705036f06dc184430f84d60c3a0dbc1b7069f09ac232830f879610120dbc4ad069d05b611f816d0aed062e0df825882db1c1403a85c1097201b411f83b506121c0c0e8834f0a2205b41188321026e062c2b5416d8c1e170411f8d9105fe0c3c2b3818b1e7a06dc0dd8dc11b9a37740b68dce8317145463b8c850316347a288c4b900da0c243818bff069d01c62e185c1047e0c7c09c80c1031601c474344b980ea08fc5ef85ff0b8e170c25c8511018211bc03a45118a22145411844b997be170c60a8603047e17fc25c866f88de0302315c1c70c4917fe2e085768b9725942c5898c896f258c2c5897a87b725c42c5899e876b2c142c58a7a869f29a42c58ad0861321fc2c5885283bf0fe413740a9943e162c52040a7890e0c2203ac617014e01d400280a90afa161c0ef8ee515aa1a1420283a904d6159c2be85870c2e2aa43e081051b8e18ac5918aed0a6e10042ce830d04c2093c2f88a07186e11b20efc57d0b0e077c0eac88317d22caa054c61700ea001405480a681f3059c2a884b6815315f42c38b0701522b547658883099624146df8dc68153161c2be8b07097a161c2be80a911061c0c6e340a99832393203ac0a90c2e029c2c581d500da161c11f832306f201d46c883b5109e0f6c1eb8a650f8209ac33940a98c2e029c2c581d500da161c11f8d9100ea03e450d884f17d2299424287c104d604142b38d130f3e071c0958a6f0152162c30b8e7306920ed20eac0a70b1601d40ea806d0b950756053858b0c2e0d3a053c61703aa029c2ff8005163e077c33784f70d2a1eec13583a90ace19e451e8323023204dc18d467991fa21ec0e38119004e1eac5008549191519be43d8b130c2621b456641df826a0c9c03c816703be116411d831e8c5709ac2b3850d16ea086a2ffc0a700ea2a04036887b099a1a4221ac1370641029e0ea85ff014e18ac33784f70f7609ac0828581132e0464186808f05ee10d2337c581162e21e45f48aca8c5716042ff80a710f207543378a39038e2c5c308886d159613dc3dd81051be205ac31540a78b0217fc0ea8617000a04d4193807902ce2c5c0f18a390942393405381c10c571eac3b384348bff19bc2c6861700da01d4425862b14320de42ff83b48ce7159c72281188c57185c03a823f1b2207542c6806d109603e433781c70c5612143e0826b1a26159c09580a90f56273c1a68c8b14fe09842998eb88c57163430b80f90c2218ac30f466f8cde160447d466f8b1a234403ac23f1b2630545ef8c991c962dd401681af00ea0afc1fb805304b119b62868c048c370c8c1758370869f1c1407c43098c1e18b463b866a83ab0754184834f16010de61918c66869f26342c08aff18ce0c9c437834f113212141bc84b503721d9a1a7c8f51b7e21ba184c30911fa266c30d81d50612266c47e8129069d186e193834f8c3621ea184c1d5069e1634468858111f6319c19188c5064e201c45284cb1c66320c184866c869f07542c082ff069e0c8c6338b170c22187c265877f10f10d3e0ea8581069e265c33983270cdd19ce094866f8c3621e21a7c34f064e36dc0e68521182a13f45ba434f98ce07560ea88fd11721634468834f118a23d445282f70cdb229418681051c9a1c04403434f83aa23f42c0867f11f5075630b81d5000a0d3c2c08435132e093c08281091c9a21e20eac67f03aa2c0451e81cd0cda266c1a78a81098e36fc28f8e6f10f50d3e3378a0083ab19fc30b858d03aa19e41da80f90f8a28620eac23f03aa27dc4c682f7061a0d3c084832710dd0d3e17b8f29061a084c084867283ab19fc1a7867d064e07544ae882709962e5a0eacf29049e084c082874f021221040e68c43182a2f7c3dd85270592151c320881703aa0a721a7c617137a0d3c3458b968d37159c18c46918e0a2c7a345c4cb1d9620da33fc3230cfb08fc70e85748cf329cc2c68b008ce736bc437458f8c2e2c5c2c787048cdf266c17b8e4f10f63bac186466d91fa2b34605899a891f123c0a04669865a37f2331c7eb14cd02960f180a489431434250465985c23a244fe46478b5e03ba315cc6d132503e654280f9152d18a60dc83208c4f041437946259986))) (q (q (ReplayFast.packedGroup 6 0x6da2b8c823097a20922b7c393172115ae3e585238dae1cea074c54101d10ad624482b489cf020c27343db8cb63292150c5a3013d02f615182a105ae09fa057c0af082202f409183da879f01441e744c189821334431451b9c0e095a288c0450c41142e022861c84730b6c62b42118472084225bcb1f0afa2caa1dbc3b70b023b3a108c27304210ede482857d11f90e9e082803885530b84052413193de32641d383b7005a04c415444ad82fe122c1c286071da5122e0bf837a8327064c12c403d807a15f4245430798f20fda0c0c181060d122e44c856a88e30e4c21042358b4608d2207c4b905390fee2d587748793034c14f43b589fa077a1a1c17106850ebe05786f086971f0402b830e849316a4255421f808209620eac11d000503a61d78cbc811b0f141d885670e12391c2b94075826e390a022c045011a07540748075008a388410f85811a01087e4b68585134503e60f5821f057103a6074858d0b0202340228e2103aa3b2c54680f904920f1424288d31b7e132c7238d9714e9092607c86110c3e132c2028a7483ab12140ea40f99d962132074c08d008a03a41dc86f919d207aa074c0f900ea023402280e90b0a2a5c12483bf151e296c6a28db514de19b453b424980ea2a5c0468db5080a29da074c0f901d201d454484cd00ea03a420740f981d203e210fc48909160ed207cc08d008a121407c81d587721be46cc81eb1cc21904302834b096e390a07cc08d00ea3b2c4418585109d03a67108044811b03e40228e21011a03a42c0897c81f3011471080f9011a03a42c0882917d2269a074c075011a260403a80f9011a20b4262804500ea388407c8c7103a9023602280751c420f242c0858d043e02340748619098a298c56c8ad316a6117c54d866d156e10043728e3904c2165c2f6846d02d60ce414989e281d302341e48581008a3884381870515b1023602280751c420f242c0858d01f2034430b88870492220467884fd01d220642d38ed7011a04dc72a40e999e213f42d7811d01d2246c1918ccb10850fd62d38a42879301141e4821300ea03e471083fb18e211c42628ae115b63ca422683f488e3223c4448f291076113617f88ae87f72b5425688828793087c02280f900ea38840ea858518e20f242628a6515c22b6c0768c21153a0fe46a286a915710f264478889109e308407683f910aa1aa46a2886883ab075456a421f808a03e4710821f0b0200f41e4898f1052148c0e488a687930114710821f0b0203e401e8705110e2c2c56c810d13d1087e03a80f902ca01d40228e2118e2103a0b2c873158a132c42f40f9808a03e410f8227026a0f2207cc32702ca01e412d823b01f1059609a8327008a18341fd85a517060cdc690816500e6142a1fdc135008a2e0c1fd440f8e0a2caa1dac227043e00b2189c5350625059609a840f02c907ae19b83470c0632fa05fc0b1017e11e203ac07508d607aa189c2e9080d07ae0f5807505e312143e0826b1d9608f6723811883d7011403a846503d6089c22e84710c1a0bc409a823d026e01ec06085731c0a3b6c5a7808906261a5a11ec13905e107ae022807503d6119432d859f068e38bc023823d0bca096422e8e22847b01142cf82dd05de01d4232838b08ba08f2178c4650add07ae29f81eb076a167c2328471071608f668980c080eb01d4022859f011a083e09b87ce83d7170c11e4075808a01d4226851105e215c438281eb0a36214c5468a7b0c26083a2b8c0450b3e321c30b84c91c7a38b429a8e47005915be2cf838b09690bc619187751a9e112c31882f08a233b2c288451b8b0a24245cb8b0a8a230114226859f0716389225bc0f10232013c25b44b9982e0a7a1a5ce3d0696180c2a184ae896f0d1c1fd83c50ae51136022859f190e0f0c2268137005a15cc1d78b4e889b0f0c2cf8c870793183428541eb9492161450f414b816602f40f54075808a2e9469780530a7e167c30683b500ea14fc1da8ba51a5e014c1d785671d82014c29f860d0153087c270407580ea38f42428ec10b2101d630683c90716364402d80a909610116226814b008a01d4235826b0f8210142328e9b023111367658045808a01d4235814a808b11340228585150a161453080750296259c256884b026a11942508a5714d6351453f4045808a113458b8a7d17ba2b2a226c58b008a15f453188d312d2162c022857d029601d4256884d026a11942508a5918ba29b2184ce631bc5052e25b8309089a28cc0a580450972121447a886f038e2c143d589f705fe144437884b11da638fa288c0f319150c262888613096e0c2425c820f10fd0c2625c851b0ade052c25b870509962fe440381cd00ea0c24290848509fa13fc259886509e61a4a184c2ff06360c6409c823b061115be28d84b9096e1c14265883706a2049a28dc4b9096e11346db44b99d96052e2888585096e01d430b851b1132052c25c856b90de12f442d451b98e2144225cc3270971144625b804515fe144428d84cb1d9621e228dc4b7008a1c1458b4511896e01142c744b7808a15f428889a7008a15f425b8511110e2c2c2658dbf1211144628d82ff096e15f422680450a2228d443888f7131e04245bf8df08a2312dc2be80450a2215ac38284cb008a202424281cd0a4213f427f84b310ce04dc10386f08ad700f43824511896e144228dc4b70afa) (ReplayFast.packedGroup 6 0x269204fc5e9197101460288021148e027c50483511659014632d85a31af6014456b860f09ee292c4d28a09120e16ac07e816b02e22bbc0b084fd0ca62cb2028c46b1516241c24b89a502222f6c504845b0c1a32745df8121023a057402883e088b718bc088865b0b46116c0508aef155e0e645b346a9920e00841b68a468c4f3864321409f8b4618bc04f846b08ca2b5c5458aaf073210741fc8b250d521b8a263c271053d0b7e313819a84f70424263408f8646389a010c08f14122c9416f894304ca2694010827b064631240688df885bf241c4d2808f14120bdc13d830d1e5204241098e91110900860a482df0042250a16fc5ab011e282479482190eea2c5213dc6b71652197413d82df0b7909ee35b8b29011e008413d46b7934a0984596808f1412241c17b87eb15ae1adc76588848d6f241c59285af0212091648c8598811f1f9c61a82730502368404782ff0ece18bc1b08323063205240688cb31c021b64170863906e237ec155870313fa36342d882450192382c7018d3d059e3e5435b4703838205ac0428197120d1ad635a899c8e0315dc4d386130a151bfe00e8ea48dfb1af448a46e99b1e2242361ccd9152a15dc54b461d8c3a39f43098a8c8d1f2a2c54c85b71521074653981d114310136029804c8cb316bc670865309a60d6a2e6c5fb069915ce2fe8ed68a3b16b42e6451b84321a3a13fc65f0c1a09fa270c81b04ca20f2207c50d09e214721e4c0330d8509fe2d28e3684c7098c28d42559dfa206a11bc4f5084a2702074c567005a13841c180e882fb180c46a853482070f242074073844a03b42d382e10206196415a825501ca01ca081c7990126057c30682370476040c13f857305fe086c0be46e784c23422081c15f011e09fa074c303020501ce03980e881f3250c5578a15072603e228bc51710351b8e6768aee8a2f215c08e83ff0136145c40546cf9666345c6dc8b2c8d9b167c64383c301d303a401646c9850e37da360c90b02222b7235fcad70222241a35ec92f0222227a303c607060601c408c839088f711ec23946bb913e042440d46b982e2262215ac3031c89015e02b82b4882b2bac20a46b5935e15ec4d242f3956a0e7c57142bf85e60afa2dfc20d0ccd06de0db802c8b2316fc2c84491809e08aa072c30101c9040e24881028bff181c27042af9eba0aba2b8c5ff1a2913162b884c5099625e234fc2190515184623f8674894f0e4c37941a18c221a7c253808d008a068473e86b48d3f01140d0808d1cfa267a308c0450342023473e86110342023448046119cfa2b4434f899e894f1f040828417808a2e6a04bc0970179068620b84a70aee01140d08976894f105c2bb8977008a129c5cd81111541129e46e8a3b1142236c66d8b9a882f011420b84a71cfa02e41c9861d0bd232145ff898b09fa38ec00a4417808a18440228e7d173602e40828416894f01140d04417894e393420b46119cfa184405c4547820a05c40cc425f865a0b8412f4489847e36ba182c3230cbe1b62108c54704210186244806084230c141084055809201522fac4f30bea1bc235acb050c42132c765887e8c230e7c4c244c78392066a253c39f073629a212dc65f18450236710808c81b734bc73f823f19d6096c06d82be812f012404b408d8d721844022808d0df204145cd84a6811b0114765823d0c6a023437981051cfa131c35a46b985e2184235acb9b12e112be24284ae8c23011430e86110c2624244d3869f15b11abe32f85bc87630c943e3402186460082046c48501190ebe1e283b10b0902be1d786f1190a0e2405746a59cee387476a423d890a1eec038823c8d47121411e46a1826a2e0a0b1c13502c51a7e0888b9a88e3036c151413388e21012011c13300451a760dd80c08bff12f42ff40978cce025c058827e8c5318a41a4469b8cb6116a260c4c114d2131442946978cbe116a349c86b0802215a15bc2030d3d005e1c08017056d1a4608287288d1702ec1bb404d809a02f225bc2c9180d0c7e122831e83d70ee40f540ad896e02b233fc893164117b62f68ab28cfb2b3c25f8b028c9319c43248548899b33cc02485be898f188426684c710ed18c6318867d03a223e233ec8450c62232233cca9114ba10045384673810e0a3230cc88b111a16bc44845818c32202a1f0c67307c21602339ce0d1a7e0fa470743e187de0f846a0447b88f610da304cd2b0c1237522c7cadd0b1e279a2e6c57b01dd0bce05880b30b990afe15f82f28cdf196c32786510b5613f41e585308cdb2b7c2d78ae28ccf233414e44b7896e2b3c1cc839d155512de1cd839d153d11f625b847c884f0e1c21382688c6307240e38a368c3f15ec446461990ea0734422436b8c320daa22dc62d08b518662c6858b10f518261f28dd68b03350c1f28e10896f12dc2c08587162d17fe262887687ab0f5444645ed873e2b7a2e5c2651179170e01a80e6891f2cc4247802c8b83204449784c310350dae446858910f90cc61b583308b2313ec21b405180a20f32213c4270ccd02ee05880bb03cd0dae1b5859089571694255459196b62a5a2c7c265125d126e24d85ed0a9d0cc61988a92894304d425045858ae6159c384421f8b460b9411f821f05450db61ad836d049d045652787b9022a045c2b94577808a39f2114ca4f077e1e741148018836f00ac172821d0b46)) (q (ReplayFast.packedGroup 6 0x2a645488019125229741a4861502d6351453888d7010e06cc37a8a6681b314fc17f804b0b3e34941098311020a38a406c80db071e15dc0e7ca91115e006206cc63b08ea0f2a007c12704460bfc16a853f0a820ad400d8d25078609c41ae800f049a09040e7831c801f003c2d285e508ae036215ac12705aa169464f8347044f14fc06883310a82336411182ff044a089c1c683c11bf6090415a802c8783090c21a802c871b1b0c61e8323071a2874165892885ab32f409340a9844e02a2111ccd905aa0234111438d808a1872111c9d311ae0bdc111866285ab0b5404689d305ee235c3f5830d14ce1a4423942d58c460b541098f2913aa15dc4e942d58c460b541c6438f953229ec46c8c0b14d10e360468a9913a6235c0f9c36d1439074608887d70e6a084c1c98eb6824f049c31181d0824f049c50c838d1cd22a0a0e8c38d15050546242865f0f8207cc13581510965049e1c78127150a1b0c17f827d04c229fc2bb8d0907822a0a093c9cf150a0d444b382f714e60d841868367024e04140e081d115060ca40b1884a8783191453e438f871a2304541438d8aee2a121c5c3230db1079e373827c83bf26542bb8da28367193427e81df0b2d034e10c8cde804b0b843b38323004a0dcc1b889fd0cbe034c0d9812903cd019e32085a9071d01660338045071604144a98059116e044402e801103410e2e5cd8952845313ec114405980b2019e66c89fa80b3023466c89fb00b220d40338ecb1391019e4fb8cd913f6019c4e6405993ee33644fd89cd0b1601621a2c9470b5a252a18bcce307ca335216ec0451dcd09d6022801884e7042431242718036335a115ccd90455095e22186d4845708ac41842378b260052100c915125e1bf439a404b8b3e012c306869a83031a4c445404b88d6196c232859f0096060429884f7071612c20f9c4f70a6106062cf84650c1a196c28785250c4d029e17f8628812300542db89b2809718342cf869b0cb6119422e852d0c4d00ae42b8e9d1015006e17f834904e60244015801b09ea029c2d084370bc63cec0258d8b0fcd0246053801b0056024400740a7814e0eb41e0856118ea3b4c0c0802d0a8a09d43f340a78fce006c0c086cd03e6118411b83cd068a0e3405341f3827e007402980470bb907be5f081ef0ecd029e0158637043502465f0840d03de157a015c2dd014e024400d862d09ea16840f9802b03de09c41008752814f006c0f9809109ea00ac053825685bb024400d84f503e600ac5f08c7504af16842308c731e1610da0f9c4f50c5a07ca048c42709ea024416e84ad0a89024600d85a1012213d421385e5062e1514162825704b23cec21b832703150c5e0bf8665091501860308316884f024431684f50b422f8427282718b9a190a048c09104e209ce2728be084e3006c04884f50b421034138875304ea14542a242718c5a306c21340918b4213d431686430bf213d41af848b08ae11a42ad85c50b42179200dc01b0b4213d431680910c8612b423b85fb04f9024604887e6836f05b402b4091803613d431b8439095a024413885130181006e0db85a109ea18b427282730036190a139c5fb0691006e172801b081a168410e82a31d16024c139802c80371034013801b0afd11de1388544836f2f8427a849506be17e42498439012606da21cc4f5095a168431685e1098e15120eac3ff03a90fd630683f487ab15dc4d8422b8aee20ba06dc6030aae0a5a015c02b003e08aa05bc4770d69017605b857d01b624b43118ac500ba399c72e8ac90c722afc3238ac280bb15f43118ac5065202dc5608ac90b66017205bcac90afa0f5451180b706a2277c31182ff0c8a2b1413e8ac10dce2b0a1eace690af902de4bc857d016e0ca41b2864f059217ac30a830b1582084c73f40b78afa036c49685ab016e10e456240db8afa036c7348a2281b72b0c2be862307aa09941b08281158a0b2c25b8ac7065225e4794869f1a12084c55f80db158112de16580450bb50f562be85df158a238c4ef84b707aa21622efc6230afb2b1c2bb8ac8896f0a041958c3c87ab071c2934069806e01a21b4c54d16990c4e1898f0310f90c4e2be861e81ef047408c80f7057105960b283d485bf2f3c5e6864282430114518405d81a2382a010c3510cb1005e02e8083002d00660108a470242282448382df15ae006458481cd06262692028c1cd06d212dc5bd4019934a006402882df0d7e241c56b812114121fac592814905ea2274122431398d60562174c64b0a410b7e1788b090042291c48381cd0242282429084fd16ea322a00cc9a512860084523890700321afc31289070042291c0908a09038e1b6c44240198bbe2c546498943134a0084523801905962ca42ef8b151c5a167c64382df1c7a241c557809d010e000c174819b038e221216fc59f1c7a00845238907020a04243948885155e0c4c0438b09039a0b7a2efc9a51b8a045618583110bde03e608284a70aa500664d289430042291c4838019162a3714626401981f22abc27d89a50b4a0efc64f81150426089c2ef8018822b03e455789a5128600845238907022a293c44281050c5503e64a18021148e241c20c81431b8a2c541b481cd161213dc07c42df942a0e4c16f45b584c2319222dc40119c104860908b2c87c30d8c2ec41619e52084c1b28677059209842da41218d52) (ReplayFast.packedGroup 6 0x82a044c0b90112025c05a86d70e8502e603e80810dee022c05a80b90dae025a05dcc41024d025e038872b01121c9404586230f261cea049c07100fe01f4395874b0dea1dca044c097011202d404987410f6d02d6460808a812f022403f8083012e1cfc3b08730812f022403f8083016a1b5c044807100fe020c3b08776811302ec3af80bd0176022c038878b0112195c36b87d2811302ec038878b017a01fc04b87d3039a02240ac87b2812f022c04b813e817b1cfc05dc08b012e03cc08980bd027a02ec3e4813f89e2051c5f3413d8dc21b5c39640bd8226022c04b813d0e721fb444a84f1017904f609e808b027e025c03f807d0282225427884f30e66017437a81de8283025c04180810f9613c436981ad0fb504fe32a86570f9504f6045813d0caa148a09ece670115044e07980710dc21dc2079c08b012e01c4041808109ea32b4079877d0eda1e0a079c4f5012e022c65685a917ce15ac27a808b012e16a45f380bb0e7202f636b87c88177020c040876c811702ec39e807f00fa066408286f1011502ee39e80710f0e01fc03e87bf0dae1f440cc81050e821f043d8408b81161ec205cc6230f9502d601c87c30d961eca049c03900b901c6038832f0125025e1c185788127025c3ef860d028e01c403f80830d2e1efc04984db0f6213f40a840978dba1fc2049c73d00fe01f4045c6f50eb901c673487fb00e2022c73487630f7d022e73487d080e339a40384089828e3b0a038c73d0eba01fc03e80890e921bd43d8819900e20e9a044cc010f621fec041808101961fdc3b687f080e30e4c041807d01021f8c3ef8421077e1e8a030c0451462068405c83931726011430b86210e2227bc2624053827e098a007c00f12dd013646f8a21039a2a92023c6b912b100e6242806100723b2c0238053009a17f405d834e809b018401c8ecb008e12143078203096a04dc2d840478de6013c35140399d9600e4342810300c212143078047009a1c2403887bb079a19040494071809a0184023810301e5013601c8685090a18b431a82b919820222023c0470bfa3052023c039090a12d409b868500c2183c45f8209008e050410381b900e21d9c320808a808f1bcc1dd802c807300e404b87c1008e13ec10f8472808f121404b8390807300e424280970ce900e603080970f82040c242860f027a168c0238297007218d438483090126007c3468d4f0cce06143b38112808f04f42d18097020602d40308671029618bc023804d0179052e30786490e1104f604b87c108e5011e24286330c6a07c414b804707a9025e04b85a90b46040c24280610c66183c09e88bf061e11ca09ec10300c2025c31980f381e61c2204bcb41047a121404b86350571025e242860f029604f4045c08b012d052e0308405027204dc05a860f0296054c08c80490546252434a863b09f613cc1ba81a1082a0f0c6ea8d2b1b96376c6be8dd90c120da20a5c315190a029a05ec0bd0009040e2d38e2b00c215cc3848541041e161205acecb016a040a09ac35d03bd040e1e587bb090a01c405dc3c10231024e2a482b7011700742df406180c2024c18082ff090a02ec045813517260c9c0b382b90c820c7c04b40bd8b460b941ea8192811702ec181830105fe022c08c40bb8de6018605e80bb06020c0c030802d1d960ea41d68601075e02141c982f502320ecc08180450a2202e45fd410388460df446f40bd81760c04181802d07523b2c1d68601075e0d2a030c2f101760c04181802d017a01841d48472817b0c0417f82330b460c0c030821d05ca0ea405e4061890a13ec03040bd84a60a7a05dc30105fe022a049c30105fe02ec045c103090a16a4049808b009e02f2081c01f090a01c4320804d095e1bcc2528096817702ec27b8ecb0c0d02ee05d81b70206168c765860104923532081c1b70c0202ec12482ff03d2173c0a58ebf0676155408141b785c216f405dc485017614ac25840bb8ace18ec31c830105fe18043078ecb07de0dbc0db80bb0676040a1f7cecb03d10c7e128831e876712141d9820a87ab0104238807a879b0ea437943cb816a1a521e1c6310b010f06297823d823a128c11e811c86d70dac13843bd87fe0c421d5c3bd0756159c306853f1932123a1dbcbbb177a190a1c7c6bb12290406080807117ea0e421a1c26106850e36115824f06390df642b8e4f12e908e617f823886bb093c02c433785d20d9a198c313016e04241db8edd11fd0c4e189888310f20cae2c38018864b014c33541dd821a1cd2011c1dd004507d615381f5122d03de1df8729088a013c07b431d99b20b4e41e80450ffe06841158b9b020a2db41be4057803613ec02b8729077e133207bc0f705a50b561b28f290592084c688829c856b13fc329427199b221442bb8852848315cc255420b8f7618ec10541638656058a113c327091101a61f7806881cb0c9c0724129864a04a2111c3d5135d073e44c867c83670f7c2e040db85122dea06cc109196102a61098050801f049c1118cd9001e0e4c05483bf01b2011473e8b9b11b2044453440d991ae304453340a98726023405482ff0c5e2a6449488d714ba2a4421083f90cf23044533826f090e13f44e38c6f003102a617f8e5d011a073c54c400f824e003c11182ff0c5e183406c80a9066d036666c822305fe14cc29f854301b20cc4113808d1636)))) (q (q (q (ReplayFast.packedGroup 6 0xe4c3e081050a1617ac2f380451cfa0c342a7899e80c304f401c80451cfa0184046813280c304f401c80450c4239f4265808d1d962074030887e827b142c30985eb0bce01143108e7d02822b64380813d011a2c5a0a0c0450c4239f40a0806d098105060a0845f0341050602286211cfa01b42b8413f875628a209ec1ed0a9d04ce5828061127504863078203064a1244163400d8a96003a003c007001903de0038ea881e7001c37740d5800e13a2065c00709a902f60038e8c8173001c747405f80be32aa059cab1125609944ed409789e2143412d409395ca310c517408b810e2df2044c7eb1575020e0418cd915f9020e4c58083126e02340908ae88107020c01c8abc81073364479898b0222105c57e4081850a0a246f5405f80ee2eea01ec31302ca00f40e7857b003100ae224869c802f243448585af121d004e008888d0026215c44588910c32176400b83f9083a107c3b68e970b2e0e4c142887d0a662bcc40d4017802e00ac24384f304de04041bd402b8026215c00b8181083e00e401540118026215c01288751116017c43e85371122004443581810dd2167471d82610bd21d8465c816b06720a4c169401180be21f400b8011108a08ac27984870196365440d405f802e00e4405881b0026215c445805f0a7200640ce8ba480bf004c445859f0022211432e80171d8606041fd85968027005c4458011108a224402f865d16e2004c43e8177003214e42db824109c21662009c88b0456005c008884500be2dc418e82f71016004c40d8f2901960b9c109886b068605ea02fc88d0c32175402f80170d0a0daa02fc01709f603da00bc0831036020420c822b101604741ff805f004a2184188821304aa085410b80ed099225144dd8483002e36a2041c22b07fe200404085a900222114445808310fa0b8414e82611aa616ac73d86188107020420c83ff1016017c012886110ea08ac390854b000e1cd418887eb06fe00fc2f881f705f6251425d83a2810308ac1ff880104560ffc43087350102206c42b886107260e7c58d887c8103215c4058281010e102c0ea405f8102098402f888b0106223411a808a81070204130805f11161b4c684809710f90206008884500be21840418213011221f4170817b0536020442b4089802221140af805f8456206c02f8089050e0ef2044c88b0112020c12a859d0b3614cc709861881171b4c43e405f80be02261098083877a08aa02fc81b07fe04740ea805f0106145c04e85070166007c2088d9b0506367a041c3ff011210ac0418eb704a9017e0ea881b00be0224216842b051e222c3f08254811304741ff80251b36095407684c91b59017e08e83ff0a2e027405880b3003a007c13c84111b390096044808b00be0604012881b0056024c1ff811d0a2e075405880b3013a0354209801d1b3e366c13c82831b39024e012881b0116017c0c0880b0266215a012c03907fe022400888450456093c01282d280bf022c00888450c5a13c402f888d0096024c12a80cb035211ac1ff811d078e02b45e1409380be2234025887d0116215c44584310256218202fc89109e218b44458011108a197c2d78093035a017c43e409382ea022c015880b04561bd40cc8861020a121c203408b81120044422808b05a6009404582d30c5e0044422827f017208ac12a8310811702e4127822a8113084c11580b90621020e188822a8023022443e80830456202c00888571826024a008c011111a119404540b9820a1f041ff408b810600e404540a7862210fc5bd40898106004411a888c810702240418857030200ac20f408384560044446808310fa168440581d110c2015c39481050719020e445881b045614dc10c880b18820c442a98861020a15ba008c22b017221f404180111036034c40540838172020a008c0a7020a222c05c887d0ba20ffc008836b0ade28ea053c0b910fa022444585a9071a147400c823f014d02e605c80bd01e60e3411580b9017a222c079830d05ea17bc4488113913a3ae2079c10504520ffa05ec0b9111602240c08a11012d02e6445808910360b2c05c831d09c237fc05e81811a12166c10280188173206c165822b0172215c05e85b5051502f62d2888b04262e14076801904e216b42c18d468173206c445808910d6100450880190172084c6638393083902e611585b51c61024e01c886081130224448408b86c2202c1e183ff032a31ac1c640898456022c446808910fa202c069881b1116024c2d480b910c20ffc3eb87350a9a191a05cc093011608ac044887d111a202c069881b0c5a0d84124812b0cc102d674b83b50c99024e044808280bf017c74b408981120b4c049888b05fe22bc04bce5d0031024e04482d30116223440d82cb05fe024c015889d0519024e045888d103608ac405809302560744430409386c20f0c293408b81120b4c1b0801b10ae022c02588750126206c405802b078631fc0cd816b07fe13cc2438c2906f5024e11a808b81120b4c00d8083810608aa044c22b06da202a041c85710fa020c4308c131015020e43e888b0a6e00e412a80f90621020604284ea80ff25d445580871229001e003807f0aee1fca03fc00700fe179c285407f810602042ce407d973a07ba038c2250049001e044807100fe1c343a5807d012e0424003407f8112024c04b808b00fe01f41998199020a) (ReplayFast.packedGroup 6 0x494035c5f9096901a60348b6880470034306860f078e008a034ccdd001a0fac67a404580122d44002860b0c1e18f403b8b3b01e235444818b3705462d1c14488130366049a01ec06114a100de0308012806b00245db80771921002e0228450800b001400583f6806315ec195400b801610bc002400b801601ac05f8037000a01a401e803518762e0401880c4806b01a431e80090546183430781570c1600d40628b950512314c0d086fd178903161ef80e6807b00dc00283df00120322005c06b017e00dc0058005007a08ec1ef80090832114c2198069018a032664485c31861031603480c5187604ec5c040c5806a1c5c33d868700762e5411685630aca17245d1406b817e00141ef80370012031420c8425086630fc646806b17310316002842f0c1a183c0ab803718a6068463c863d00120a8c305860f187e32345cc8bc905121bf205fc037017e2d9434c8425018902fe002842f017e00dc062cb4700122d4459b82890c7a0a8c306860f02ae182c62981a10dfa2cea05fc00516c20e047718037168e00245a8803d07be002c20c8433166e00ec3448ef111623a7c5b98563029d0016005860d0c1602fc002403d806e00f205fc037001208fc12c405582b6015205bc66d15b9002e005803719fa33140d88b6f188a00d40048c970556033467a8ce307d21104079406b855e00ea034c009019a03145c4403d80120962005c449006e0024005803d19aa2dbc64b8c45019a01a407084630aa214a423c83df083201ac33d868709da00ec5cf829919de0dfc1d080090c7e18dc31e8cf509320b7c02a85cf02b60dca034c009192e2dbc01b8c45019a002c66a803d184e01a434086d1017e0962034c06b00d202da05fc009192e33141b182ab0bf615640bc80c918f60a045cf82c104ee035c0158348807b00f45ae803f168d002e01b800916de325c6228cc519c6033401a800b08c6154429483df017e01ac20c84330cf62e7c343803a80172dbc01a8009192e0aac31f860d0c6e183c31e8c27034605dc21d8cef0d320e242128b9f079e002c16f417796de002464b80cd02fa03ca01bc0370486182c2fb857500c20064068817682fb0fa467a4177915a318a0a3c569003102565e28569176101961fb800d00ca008c5b7406580ca00341f883ed16d101960068b5d028e334201bc03716aa02546578ca300ca158c2b28cb30896053e16285c8827700c407340659942328c1f580091902033431f860d0c6e183c31e806518aa0e2465383c91d3e0edc3758beb0d0604ec16c4065801232040668ca1084a01944e58ca6812b002412e4037812a002431f860d0c6e182c307863d19022d5465982ad006e097465781ff0ba60fc45a2828109220edc65584991d0e0b7204ac00904ba112c162814f012a05dc2e4409587260fdc04a414f83fe0e4c004863f0c1a18dc307863d029e05f4376849119022d545c68c69076e008c142800d13de1ff20bec0090c7a0a4414f41778ac632bc0048c8116aa328c65380370459053e1c9863f0c7a10dc306860b047e32bc5c68ca708362a9a032cca108662e32011c06500460c5a0a3c3f3108d02de66883f119e900f601b80351871008e01181a716c1008e1f183eb16b90026004823f001217dc2ba40098012183430580b7007a001401183230c161834198863f0c6e183c31e811d076d02de01e8323195d00f60308009007a182c0688176807b00240a385fb1c3e0acc306860b016e183c01e83310e89051e03080090c1a182c2fc8147000a11f4689817d057e053a0bec2e305ae16520a7c60d0c1602dc00285fb08a2116415d82bd0fce0c640a7824d188e332410c8892828f32bc193814682ef052468141478c7e18dc31e813905be01dc67a41398c1e0472011c07900463b8c0f240ff8ad209d2004c0ff0c160bb40308019027231841728ce30ada0024681413985da03fc305806100320b9400488ac81ff0af412382ef01fd049e235800c81ff17ec77180c102720c6a05dc35109fe135c65c82b50bd608dc19e400f86a20b52006c00d06520a54006c06112de235c0068a99001e07ca006c1470d862a6400685af1521003654889d3001a17cc093400f92de235c0bb8929001e299c00680ba801f05dc494896f001e274c0be896f001e274c0bb892911ae03fc52e8087032619e420f4193952225bc00789d305ee05dc49484f3090e0c344918105089d03fe5f68728801f003c4b781470d8605dc494819301fd05de548896f11ae06a44e98bdb02ed06a654c896f028e1b0c0cec5af0fce00e4094826107fe09120c9c379045d05d672e815f0dce00620a3cda112de05d40258127028e24a410c88d718820c445338185820a0c2c2f78d770a11051e0ba81470c5e0a84533804b12de235c6088465015905d650e8a7911ae05d453881f9153106060e68520828f0604494814712dd06064b789d3001a05f6254812682eb25bc00688d702ea24a40938c411952299a0bac17512dd051e54889d30b463ca410982e516b20a7400c868f028d05d611a812702ea297446b8c1302ef00e453341758036274c4b782f70072299c3f588d68193032414482ce82cf3ca45074165940608644ac40db81b60c420a9c6051dad052e1c98c10828f09846dc414180c23364512413d82fa04ce1108210811b13e42b983f480c3023409e8061080a)) (q (ReplayFast.packedGroup 6 0x6c61a8a3e815702ac00dc99d11fe006c49f806d10fa10f4066406d838e09ca00dc01b000a23fc0368b20819b280c590836d11fd02b6608846b015902fe6618b7a812f025c58188ff133a02fc00980c1821231ac65840bf803602ae0948a3e812f006c51f8669012e13c42fa81010ecd025e04b801311fe2b3c085801b147e1bec0b589ed081d025e00d8097147d006e47f80ab003602fc0e384a110f902fe4ce80ab11fe0304016401b85fe2c0c4ce801b159e361470f887c80372c0c4ce836111fe00e449f80bf163a006c555808704f63b2c43e40c98fd62b3a055c3610cfe280c59080c916061bec0b580aa81931f1447f40c59c2a3ca205fccd3147d01b61b084d1017e280c58c844d003200e45678111006601b443e40c191fe041408886f1159d02fe00288ff147e0d440b880ab81fa2672053c06115bd028e17f862f027a271a050c9c3028101de2d484f900ed000600080e8812b000434d409380020f6a044c0010141020e0008de280fb000410d40798002082203bc001148501ae000820c80d3000410140658002180c2ff405f89ea001202bcee90506374a015c5af002900962c1800c80470d440b0400984320f42002c05700c200ac57c87bd11e20014011808300122a8c1b6872f004a2aec0888c110fd61f5c6098ed1072600fc1cb85ef0bd6084c57380d5198e1b1c57a81491d721b941588ccb1e41009676580248013009400480e502d90026041805700c200ac57c88f1000a008c55d8c110fae017c57380d30a9a24d42d4800880bf018401588f1000a2aec3eb821318220e4c01285a50d420bf2002c025000a018473c898880af009403080a3131200140258061004a028c57388f11d962aec0888735008b0e7409340238046009400280611cf228ba01ac14b0f49009601a8061000a23040124041873a003201ac0830aee00ac4c48083004628bc4788109038e1eac4f9803398d637c2016cc6b032900ae46080048023033c05e40058022188c00240118046010402280050066167c03088f1005627cc4c48023046a24d404980db020a04440848c871576004471e80351c5a2a8c29a802d18fe05ac055403380c226244788023000a174457380931cd60aac0198abb0222304c053403380c223c40118ae715ea024c1648537005627cc4c48033126a086407c80da806723c473589890a6e073401982610b320ba404140558432045201ac23500fa167c02b83bf0e52045c2c8402b805600d4451402b80c2015447840058056017c00289f1004628b44778035839a1eac0414005800a008c01a804180c228ba01ac023005600144dc88c312b60bdc12787eb020a04240208140800b020c00288a3005625443e2805e800b00ac02f8065000a23c445a8083006a23843d5824f1b0a07040828163100900d61a88039006a226a002c02b00be019404180050e0a12f476588e080cb33640e680830f5601844f9405f83be008c0158059144e23b402ac36d010501160308ae4808320fc199820a806709f414982f502d6095c185402b85fe0184019802b03b500d601186b1118500ce011806100660104517403380c20bfc019803515c900ce02280610066020c01182ff039a39ac1aa8353069209f40b5826100821ef457a85af0b32065404985e70a7614f40878107059a140407b404580c22624020c2ff006b0d240dc8329063500ce0308cd915f100ae19488f0804739a40308023131223c401589f305ee00e4044402b8106008c57a89891b42067457c40238046368457c4023810624d44c4802315ce2bd4710801901be11344f9402384321ab4794801906f227ca004c64715e9001645a88ed1db22012001c5830b1a0062000c5f90c7a183c30586370c7e00040018009005601e462884b500ee046c5e88bc505be36c4002400999ea000c67c860b19ba31442b28274800b159400c4003800200141288061000a0004004807700c2001400080030013092c62d8cf50bee182c66e8575028d000e01181390c7a002401982a3004600ac0308005000218fc30685f70c6e182c30782df0006204c125846b0aea1142019c60b00c2008c009802b000a000430685f70c1e092c0198035008201145d6854d039e11ac2ba80d0808b0004307811b00d50106000802b000a18fc31b860f0c7a0b7c02a811b184e05145f74035800200ac002860f1786015408d8c1d028a2f8a019c1bf0001008e011802b800a0c9c015400380122eb45db8289000500ae030800500020024305860f04a201041ff802b0496062c31e8009054618fc30686370c160b7c5d68bb71786000c2a68289127d00ae000860f02ba0472002c005000201e4000860f0bf2017c08f80f10969008e03c8000800b00346578ca307ce32aa000c001004618fc2fc8005060e0dea002c0050c7a0024011846b0c6e17942fd80450462312a000c0010046312c00280090c6e18f42f2846f058600aa000c5f7008a15d4305800116c22d2c07f8b6e800317ec0028023008a312c31e827d03760f7c2e880090c7e183431b860f00ca11bc230802b054a09640978281024600d45a2803317620b7c04a8000808b0014011846f1896112411d80c1189606f4035402380d201140028465004501a603485f9001a01141f484b500ee183c30584c9178a0554651404580d202fc59f804500ee2cec0aa8b54817f) (ReplayFast.packedGroup 6 0x77c002801b0b5e3a5c20081a70b52191c2c4845f0019023600280d301f1019601c85d10056069c023801b02c207b400180650c82011c00d8d531d2e10c413083f9042612b428985d71a1e0a6a032c1a702c2000c023801b03da17440158d530862317c21140479cba011c07c80030032054c457404780ca18b40b180f9008e012c27883f5011a088a023c047034e040c0b080650c5a058c2d380f9050206ec0ef80d707b2003406482230f8a059c09f80190c2a16cc40185010bb20d5c1ac80b901861e6435987a4819336843e2816680cb00e4002816301f2058424080651b42012c0b380bb03bd019602381a7000a01940b1408d82ce372407e4065844603e4001802b08b6032419c8e38808f03e406b80df005604540468167025601940b1804706a2385c327406580060bfc032812d915e0062032c2ff0ae614fc09989c712620192095c08d02ce04ac25080d7006e07440b9803302c5045606f8223000604540ba8166822b037c11180f903be034c002857306c219840ec40df81ae03e46d0804b018a059c0ef87c502c5036e0ff800301b6000c0ff8e2100a1036e0158db90031034e001803902c213fc24080d302c605bc06b40d38072225c0b040c5800618bc6d0823501f2059c00d853701ae1f9c13080c5000a275c0d3808903f2077a062cda1046a006c00187e704c2354c06b816701f2168c04a81df039a0cda026c1a7033a062c0d0804d017d02065c7876680fb04a401b4015802a01f46c382831b1101f604086c880ef05dc0e6813c80cf0e6c00640519aa6006a00acdeb1b060a146f64013834e08640d4400782d62ed2001c0030072001a001c01302ba04ec028815702da000c00d80d30029000e0b68067034604ec009815d00a2055c16580070006050c10981ea800705b403381a30276004c0ae805102ae0b2c0068143142a176c1098393198e000a033c16d000e13ec02881570276004c0ae801501a6323c00d40518276001c009815d02da014427d801508ca05540e68cb5017d014600a816d0276068c0288155010e09ec03b8037087a0452028c0070096006c00a8219030a0c42003c01302ba05b4003800501be00540f8836d022a014401984a1006d0146062813b02b6004c0b6815d0fd60bd406d821303e2001c00281550eae014403e816b00cd03160ad801302ba05b400a80db1822310410983930036349466381570292332a03bc01302ba037c1a88365018a0052003c15b000e01dc09d812d002901de06f84d1037e1204140816d00ee13646358114825b004c0ae800702aa05b40f881cd017d001e00a8007029e006c06f801302ba056c003813b025a0d4408a82ff0096055c293834902d639b432583e0829f04ec10c80da825b004c0ae813b01be0d9c1b286b103820b240ab804b0036086418585eb0cdd03f672e801881ef0c9c01b4007802a03f408a82810a32001a063c43d006d001e0ad801302ba0bfc24080df029e05b406d81f10fd630442f5803f000e0d541a9834902d61b2c37a815909be031c47340078fd617ac768872f182212044a2836506ce2e2c32780cf055a070c0e38503000e03dc2ae8395036d03f60b680df002605741a8817101fa005203bc17101be004c0ae8351029e0f74282850306820cfc0fd8365025a1eaa030c06100ed0536030814c816f018405b401b80c2006a056c06101590596030816482eb01840ba40b380c202ca03fc06100fd082e030838e841301841a2401780c2005a026c0610099011e0308046840f01841e1409180c202420eac06103a908060308200840b018437e401980c20062101c0610d9d07fe0308dee83ef018417941f380c21af20f8c0610d8107be03088ba83db018421441e580c217b20edc0610b1d074603083fe829301840a441cf80c220520dfc06115e106f60308d16837701843ac41b980c21f320dbc061099d06ce03089c48363018451b41ad80c22a7a0d4c0611255069e03089748347018455841a180c228820cec0611549064e03087a08317018446f417d80c223e20bcc061121905de030889e82db0184485416780c225820b1c06112b10586030898282bb0184526415b80c22b720abc061165d05560308b0c829f01843f7414b80c224ba0a3c061129505160308938827b0184492413b80c2251a09cc061129904be0308b0e824f018452a412580c22cd2091c0611569047e0308a1682370184588411780c22b8a08ac061141d043e03089da8217018448f410780c2284a080c06113cd03fe030876881f301844d940f380c22322078c061117903a6030890e81cf018448a40df80c22cca06bc061115502be03088e88027018406b8add00c2004c507890b17b60052009c061002a02bc3b3816b0252004c48580d9060a2c3206dc06115ba1f5c48540d7807202be0308015128e02bc00d8219186a059a057c061186a005405786c1049e283a057cc35192601844858947141e2ac40438a15072602bc379854700090336030894b128e16bc4a6402b80c226cc0158222819316bc2008a2b08d903065da800481570d7c00240978732003203bc6fd0b1e37bc08885cb0d81006e00d8a03133a01dc0098e5111fd01de00d8a03133a0bdc47f8ecb0191006e04b80ab0026267447f801b01822c0a00dc0050c5e006c51f80cd00ee2aac3b38039163205ac6918ace819b))) (q (q (ReplayFast.packedGroup 6 0x6422380b101c629142e48015001a00a41d280c50dbe34a46858d270d1200ea014cdd11bbe35fc0758208802b379400a8208804f004c00083c50de5000600980551d9601a43e0872903d2081c01384730b3e07f40008e3d0b09009e765805501ba01ea000c069004e00a409b8b83000101a61078ecb0231015676580130df2046409b80f51c8607aa009c0df0c76399c06f84fb011a13dc31a8039090a006c041830100d2004c02a80e5003a027437f80c903d205ac0b8818d069203ba009c083004e0074001848501be18d403c8019007213ec04e806900d6006c04687e70172015404d80130646277462481488107037c01c8635090a048406f84fb0072006c04684f7013205ac02a8083011e0bfc0648ebf041e3b4c75040c9806e081c0cb8195021201fa047c485030e1d32041c6350c76032405c84e3011e020a064c1290fce08e434582788133037c27d80390192281404c86f280ab00e406b805502ed032600d80c901a6015406b40d381be023427d80390192006c04d80130432021c0698105094e108a069c19902e2034a064c03901ce0324127830d02160bd41a440c980723b2c105409b81be13ec01c808d09ee04343b3816300b2026c6c080f703920424064410d82e235e4794807e81df059408540df8f761a54765823c81a3089c01b40c781ce19442f580ef000502ce055816705da1aba052c0d7015613f40c0405381e2044408040319b0a031a005ce690206052419180d11c16002c003803102be0894352403180360cc401880de801700dc0a480d11c1600640298df9037a02cc0ff8d45014a02346cc86950036002c1c9851a814b07fc05281db04ca043402c811d897e1d1207dc0fb08e60ec408140fb8cbe11ca064ce730136066a037c32f01f601bc0644103865e03ec03781030193197c1bb81c10191040e197830501f601841918c49020605240688da502a20472081cc3500c20c44127810b1c42059207dc32300de14a41b8409b81f6042a037c32f00c20b2417082eb02060c8c03780e70136035c03f828d04c2066c0cc81c102d626dc149833902c501be197812b05c20bb403782db00c2093c09d81af19d504ee00d8bb906f2042a099c2130e6a0e4c663801b073e004a095c06f02a20cbc081803705c20bb403083791c42029400180db0036093c10c81010862043a081c65f09f2040c0f0816882070b6c22a40fb810e043a037c32f05c20bb41648061029201bc06d824f0bb2041a052c14b01ce0f5c085406f85c230d2030c06f00c2078c19781d080c30cbc03781d105520cb408180a50006036c030804b05da006c69c8c1f1aa50296052811502060444078806f03a20aa4102800300c203ec00c84a91c42006a08ac0f9022203a2081c06f03a20aa461a40a580de07441548c3500de07441548161015e02941648101022a0644081411580de074415482051246000a081c20500c20a32052c06f014a0742077c01b0a6e154c4da816481bf093c08340c98156059c00380d7019201fc0cd81050f8219a40e840c98156059c27c825b08be054401b80d702c20744061849d1376065423f816b0009019e055816700ce117c064803702a205840e8811d0186369a064c4f904b5019e003840b00fe069c05581670192019c11180d701f2108c0cd8803020a006406f87c103a9037e32f81e3030603ba033c0e701ae012c232846b0036069c0338a1481b700ac06d40c98206012c00d80070192037a081c0070192069c055816701f2070432f80e701ae088c4018019142a0e4c20280ef872607b400d86a71451032605581670382119406482c91a650326111802b0bb102ae00380e70156088c358800701ce02ac11182cb019201fc146826101f20d443f381628157001c055804b0036032406fc07f034e11ac03384228193001c07380c9044600ac66540c988ca02ae06b81df0192037c3ab810501f202ac27f89c309b218440b040ab80be2f8402d80aa81bf035c0ef800701ce31fc0d340c982d60324069c76702c5032606b81df039a1eac07c400d87a60032062c3e50019030e261800c817b12ec00640bb8b12003205cc4d1031100161c38004816b0e14002409f84d2001204ac17f000902462868004811b13cc002406589e2001202dc48d0009011e7348174800f019411180c500ca088c0b180070b46000c0488019008e001404a80f900ca088c6d080070b7616e40b38351050206ec0ef87ab06ca074c0e280bc808f03e403282231b42059c1a8804703be027c05d4047800e16ac03282230072058424080470112035c19081a6808f016c78489d8800f01941118da102ce011c00d80f9000e0014046816300060d443278e970bd6194c2698e08811b01940628222800f000c03282231b42059c023801b01f203140b183511d2e193c1fc800680cb011c00d80f90ba20234001802b00ca0064018861516d6032405a81ec80cb03e42e8802b008e006c0018e9707f20234069806502c6030c05c85d881871b94003c6530bd613f4003833e81730b2400180f9008e006c2e8802b1aa60234069806502c6099c0d38e9707fa098414081bb06b20d4406f80b90c723a2c06184b881bf0d441c5816681a7174401580470036000c74b83f91aa6098404684f5047e176416489c102f61f9c2e384e31c8503262d480ee811b000c07c8047011a) (ReplayFast.packedGroup 6 0x24006801d001e00ac07c816306a2194c27e80aa801f000c00780170b5e004a00bcbdb023d004e088831100260d441a980ff0fd630443978ed1048a17bc01f859706fe139c06a86ab0d8e231c2f586f503561932009c64f0bd61faa007c00301d203c400b818b06a20d6c0108ce10ca605ac02f83f90025003608b8005001900260028009022e00360078101028202bc1b681608013001400180090b5e003400e80ff01e2058c3f580530fae304439782f9048a00fc1cb80cb0bb21b140fa401d800a003e00a800a801b0014004800d01e62f6c0b3400d800616bc1a886e519c2116c32985eb07f213f4704816b01810026001812701d2002408f8e8502722f6c0034009824e005409c82cb010e19cc13082ff069a303c07c40058052001400480a503bd00260028029006600240068335005e093c100801d0f8a0112006c009001600cc0118100801300cc0068009001e008e60880f0801f003c0144009801a008c0144005805200140b0800902960034011c0230201002600281610096006c0198008800b00a4019800501f200e40b18351000e03e402580b309fa031a01cc007001500160198005182203a2002c02900720cd428c80330ba20d440ee835b02d6001408880450075001624f8b6708fe17a40328c59000900ee17b87ab1dd20d6c6e980cf033e0a9c16884ef03ad00e6025801b006630441e880f1043200341004029807206cc01481668073003400540338066059c01c813d001a00a40d940398066059c140814101e62f6c00581b28047008c08b4033807600f401c8393008602940198049008202f400d8d2504262e9c0058111008900ce00580328093010c052800b08c20114088808b0099011607480f100620bdc02b4039807200f2021c1df029a093c0058058807b00ec08b80af02c20db4005810080770034003803b022e04041b680ae8077003400385a30076003c02980f101520c42007c007049e001c2d1800e8077003400385a30076093c007c00f003900ee02c80398096011400d403580220052019c10b027a051409c80770f5500c67948053062100be0a68134805b2f6c0bc4029839e093a00fc0bb093500461bc8e691b421f9c0a4800304c201c4028400d8022016c006801b002a004400f8007000200a40be805d05fe1d9c609827d012a11dc0ce4029800e00a401880ae8053001c0148b970282073c3a240298052050425f8e25006d00a6003818109fa2f8404f816b01b21d9401b401f80ca024a008c0150c5e1d9c0b5801f011200e400880e9024e046c00e87568023007c00a876702d618bc0448029002202bc0fc805c8023007c00a82ff04fa0984006801b00061d9c0b5862f0112354c2dd85370b3a100c2e882811cda270c282864b03720d940088366805302840d8401f85fe09f4130876702d6003400d80030502137409181a11aa616e42dd80070072064c0c5801f035a2d9c0ca8199062200fc0e181cb04d900560008015001a000c00d802900322dac28e844d0b5207da014c2ff002a003400d80030a6e00a4089812680530bfc00a800d0036000c29b8029022603a2014c0150006003400d8537000e00a408b801d0e6a1f5c019804104260342014c2ff02250056006801b02f200f4003800103de029c0408735025e010422f81e4801b001c0148497002a08d40064029800600b401480e8805b00d400181170053113407e401580060bfc051812c801b045c092800305fe028c0f3801880170bfc0008029186a0bfc00a800d0002002c0bb813d005e00ec3bf802c807700040068015186a002c0a58177028e012c23280ac805f30d409e814b02ee051c1938037005a1d1423580c2805b05144098b9680170bfc00a800d005a00bc025800a805f05e401e843d0c5600da016ce1f006e00b40d8806d02f900b60008037005a04740a0402d840e00dc05f8d85015d005600a82ff0ba20034001802d1772006c01785ab19d60522017cc2d048900b600080299c3e074200ac5d1019a0052013c0971429007e0d681110315007608a8116802b000c00a8019185a36e200ac001001a07cc0a582ff047e102401b83110e8a030c099845f1025004e27e80b4801b0004009800d0cba035c1768c49065a0ddc0e8806f0d16070464a81948027004c00680d7002a077c0e4807c802b000407c822300260704006865f003a005427e80670c9626fa00ec0650122096c081401588ce0582009c00d01ae004c030802c8027003407c801303be005427e805b0961005600081610a3e04a438540139ca6077a006c00102ce02ac27e816101ae039c17f800d0446334c165852703be0244736816b031e018c149400d9c3e000405584fd02c2035c01b81d1038e35240cd81df08ca01fa005cbb90035000666c8ecb0026002c1df83b90002368407d400b801a121400a800b052e04642528074801700e40008323187a36842028003002613ec00e8e210015007627d8472802b00046d08013068e101400986410b4a3664239400d8026003400a86f8801b00341358013078a000400e8049003e13ec2d2847b01c2186a00fc26b08e50076006826b00261ca4239400d9c5a004a000c0130072000400e801f078a09ac25780270086013c024800d002600040138015809e07aa006c20703d238b41e2802f0a96125c239841909f616940d2843708f6)) (q (ReplayFast.packedGroup 3 0x340b28213050203b42d28b85001d004e0028061061a0bd46988102801b0bdc006830d000a01840a6400d801a0744127400d802a00340a582f7066a004c1864015801a0cd45ed8177049e004e794810504323934009801a801b0014004832d002a005c00d800d02620064356821304bd003600d80090ba2003405d80b70ba9005e0398004802b146417b80090ba20c34775847280273884007c0090ba200640a48203004a06d2004c0091b420012004c009006a002a004c223020e00b40534005800a0024111800f000a00240f7824f002a041a007c0050012088c0f7824f0016041a006c0bd0082007a004c029000a) (ReplayFast.packedGroup 2 0x182950001000e19480018002000c00485d1000a002c06d4005800e000e002800f001a004408580090202000c17080470036047c0188d550426098414d817b010a13ac0874011800a0044005400f8502002c018800d0026016408080f1001e043c72c8027038207244938036801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29211 : (runProg 6 (evenMask 217) (s29211,get4 s29211 0) p29211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h78 h84 h90 h91 h94 h95 h99 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4739 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z5574,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z6260 u95 95),Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R (R Z7740 u28 28) u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4894 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5695,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z6494 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩,⟨⟨(R u65 Z431 65),(R (R Z5046 u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5840,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2409,Z6708,Z2409,Z2409⟩,Z3854⟩,⟨⟨Z644,(R Z5379 u90 90),Z644,Z644⟩,⟨(R u1 Z1672 1),Z6046,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z6949 u28 28),Z2671,Z2671⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4787 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z5606,Z897,Z897⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6324 u99 99),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7821 u99 99) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4941 u78 78) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),(R Z5716 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6538 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5234 u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z5862 u127 127),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6762 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4041⟩,⟨⟨(R u7 Z710 7),(R (R Z5408 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R Z6096 u116 116),Z1734,Z1734⟩,⟨(R u126 Z2812 126),(R (R Z7128 u28 28) u95 95),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R Z5642 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),Z6380,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4979 u78 78),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5769,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,(R (R Z6588 u95 95) u108 108),Z2256,Z2256⟩,Z3506⟩,⟨⟨Z550,(R Z5303 u117 117),Z550,Z550⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5964,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R (R Z6849 u95 95) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4197⟩,⟨⟨Z758,(R Z5517 u117 117),Z758,Z758⟩,⟨Z1756,(R Z6136 u95 95),Z1756,Z1756⟩,⟨Z2857,(R Z7303 u108 108),Z2857,Z2857⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5666,Z1023,Z1023⟩,⟨(R u104 Z2068 104),(R Z6442 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5013 u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1219 84),(R Z5787 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2325,(R Z6644 u99 99),Z2325,Z2325⟩,Z3642⟩,⟨⟨(R Z594 u108 108),(R Z5350 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1606,(R Z6002 u99 99),Z1606,Z1606⟩,⟨(R Z2612 u116 116),Z6889,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4369⟩,⟨⟨Z794,Z5545,Z794,Z794⟩,⟨Z1820,(R Z6200 u95 95),Z1820,Z1820⟩,⟨(R u104 Z2920 104),(R (R Z7470 u99 99) u108 108),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4746 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5579,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z6280 u108 108),Z1894,Z1894⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z268,(R Z4898 u117 117),Z268,Z268⟩,⟨Z1088,Z5699,Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z6506 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨Z452,(R (R Z5050 u78 78) u127 127),Z452,Z452⟩,⟨Z1296,Z5845,Z1296,Z1296⟩,⟨Z2425,Z6715,Z2425,Z2425⟩,(R Z3974 u78 78)⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5395 u90 90),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u65 Z1692 65),Z6058,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z6985 u99 99),Z2678,Z2678⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4794 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5627,Z909,Z909⟩,⟨(R u104 Z1954 104),(R Z6344 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R Z7832 u99 99) u116 116),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4948 u78 78) u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5740,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u108 108),(R Z6548 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3445⟩,⟨⟨(R Z515 u43 43),Z5256,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5866,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u104 Z2489 104),Z6782,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z4069 u78 78)⟩,⟨⟨(R u7 Z719 7),(R (R Z5412 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z6108,Z1740,Z1740⟩,⟨(R u126 Z2818 126),(R (R Z7154 u99 99) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z5646 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6400,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3230⟩,⟨⟨(R u7 Z337 7),(R Z4989 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5773 u127 127),Z1182,Z1182⟩,⟨Z2260,(R Z6598 u95 95),Z2260,Z2260⟩,Z3545⟩,⟨⟨Z557,(R (R Z5309 u117 117) u127 127),Z557,Z557⟩,⟨(R (R Z1496 u94 94) u95 95),Z5976,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2556 u117 117),(R Z6861 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4247⟩,⟨⟨Z771,Z5522,Z771,Z771⟩,⟨Z1760,Z6146,Z1760,Z1760⟩,⟨(R Z2874 u117 117),(R (R Z7379 u99 99) u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z163,Z4880,Z163,Z163⟩,⟨Z1044,(R Z5671 u127 127),Z1044,Z1044⟩,⟨(R u104 Z2072 104),(R Z6454 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3320⟩,⟨⟨(R u1 Z392 1),(R Z5019 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5827 u127 127),Z1224,Z1224⟩,⟨Z2344,(R Z6652 u99 99),Z2344,Z2344⟩,Z3649⟩,⟨⟨(R Z598 u108 108),(R Z5358 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6014 u108 108),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2623,Z6893,Z2623,Z2623⟩,Z4413⟩,⟨⟨(R Z807 u78 78),Z5559,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1827,(R Z6208 u99 99),Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z7504,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4772,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R Z5583 u117 117) u127 127),Z859,Z859⟩,⟨(R (R Z1920 u69 69) u117 117),Z6296,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),(R (R (R Z7778 u95 95) u99 99) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z289,(R Z4903 u127 127),Z289,Z289⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5703 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6518 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386⟩,⟨⟨Z459,(R Z5198 u90 90),Z459,Z459⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5852 u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2434 107),(R Z6727 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4006⟩,⟨⟨Z657,(R (R Z5399 u90 90) u117 117),Z657,Z657⟩,⟨(R Z1706 u99 99),(R Z6068 u95 95),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2731,(R Z7016 u99 99),Z2731,Z2731⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4798 u90 90) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z5631 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1962 104),Z6358,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z321 71),(R Z4967 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5748 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R Z6564 u28 28) u116 116),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,Z3472⟩,⟨⟨(R u107 Z523 107),Z5286,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1439,(R (R Z5870 u117 117) u127 127),Z1439,Z1439⟩,⟨(R Z2503 u108 108),(R Z6814 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R Z4091 u78 78)⟩,⟨⟨(R u7 Z725 7),(R (R Z5416 u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z6118,Z1746,Z1746⟩,⟨Z2828,(R Z7220 u99 99),Z2828,Z2828⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z5650,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z6416 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z361 71),(R Z4996 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5778 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,(R Z6614 u108 108),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z573,(R Z5332 u90 90),Z573,Z573⟩,⟨Z1557,Z5986,Z1557,Z1557⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6878 u108 108),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4286 u90 90)⟩,⟨⟨Z777,Z5529,Z777,Z777⟩,⟨Z1764,Z6166,Z1764,Z1764⟩,⟨Z2878,Z7436,Z2878,Z2878⟩,Z4667⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4884,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1051,Z5685,Z1051,Z1051⟩,⟨(R u104 Z2076 104),Z6464,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3325⟩,⟨⟨(R u65 Z415 65),(R Z5034 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R Z5831 u127 127),Z1228,Z1228⟩,⟨(R u126 Z2377 126),(R Z6668 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3670⟩,⟨⟨Z609,(R (R Z5362 u90 90) u127 127),Z609,Z609⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z6024 u116 116),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6898,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,Z4427⟩,⟨⟨Z811,Z5563,Z811,Z811⟩,⟨Z1834,(R Z6228 u116 116),Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R (R Z7614 u99 99) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4779,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5592,Z882,Z882⟩,⟨Z1924,(R Z6312 u28 28),Z1924,Z1924⟩,⟨Z3079,(R (R Z7801 u99 99) u116 116),Z3079,Z3079⟩⟩,⟨⟨(R Z296 u69 69),(R Z4927 u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,(R Z5707 u127 127),Z1114,Z1114⟩,⟨Z2151,(R Z6528 u116 116),Z2151,Z2151⟩,Z3415⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5223,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z5858 u117 117),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨Z2454,Z6753,Z2454,Z2454⟩,Z4026⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5404 u90 90) u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1723,Z6078,Z1723,Z1723⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7068,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),Z5638,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z329 71),(R Z4973 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5765,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R Z6572 u95 95),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,Z3500⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5296,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4107 u78 78) u117 117)⟩,⟨⟨(R u71 Z742 71),Z5513,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z6128,Z1752,Z1752⟩,⟨Z2839,(R (R Z7274 u99 99) u108 108),Z2839,Z2839⟩,Z4630⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5658,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2061 104),Z6428,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z5001 u78 78) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R Z5782 u127 127),Z1212,Z1212⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6628,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨Z580,(R Z5338 u90 90),Z580,Z580⟩,⟨Z1569,(R Z5994 u95 95),Z1569,Z1569⟩,⟨(R Z2607 u116 116),Z6885,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4305 u90 90)⟩,⟨⟨Z782,(R Z5538 u117 117),Z782,Z782⟩,⟨(R Z1789 u43 43),Z6184,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7447 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4682⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4889,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5691,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z2080 104),Z6484,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R Z5040 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5835,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),(R Z6698 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3756⟩,⟨⟨Z621,(R Z5375 u90 90),Z621,Z621⟩,⟨(R Z1658 u94 94),Z6032,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6918,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z4450⟩,⟨⟨(R u1 Z823 1),Z5567,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z7651 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4730 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4741 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5575,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z6264,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z7747 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4895,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5696,Z1077,Z1077⟩,⟨(R u57 Z2093 57),(R Z6496 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3359⟩,⟨⟨Z436,(R (R Z5047 u78 78) u117 117),Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5841,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2415,(R Z6710 u116 116),Z2415,Z2415⟩,Z3866⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z5380 u90 90),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u1 Z1674 1),Z6048,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2672,(R Z6952 u99 99),Z2672,Z2672⟩,Z4459⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4789 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z5610,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6328,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R Z7827 u99 99) u108 108),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4944 u78 78) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),Z5730,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2180,(R (R Z6542 u28 28) u99 99),Z2180,Z2180⟩,Z3428⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5243 u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5863 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6764,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4042⟩,⟨⟨(R u7 Z713 7),(R Z5409 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z6098,Z1735,Z1735⟩,⟨(R u126 Z2813 126),(R Z7134 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R Z5643 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),Z6392,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z334,(R Z4983 u78 78),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5770 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,(R Z6592 u95 95),Z2257,Z2257⟩,Z3519⟩,⟨⟨Z551,Z5305,Z551,Z551⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5968,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R (R Z6852 u95 95) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4227⟩,⟨⟨Z761,Z5518,Z761,Z761⟩,⟨Z1757,Z6138,Z1757,Z1757⟩,⟨Z2858,(R Z7349 u108 108),Z2858,Z2858⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,Z5667,Z1025,Z1025⟩,⟨(R u104 Z2069 104),Z6446,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3317⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5014 u78 78),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1220 84),(R Z5788 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2334,(R (R Z6646 u99 99) u116 116),Z2334,Z2334⟩,Z3644⟩,⟨⟨(R Z595 u108 108),(R Z5353 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1614,(R Z6004 u99 99),Z1614,Z1614⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,Z4390⟩,⟨⟨Z803,Z5546,Z803,Z803⟩,⟨Z1821,Z6202,Z1821,Z1821⟩,⟨(R u104 Z2924 104),(R (R Z7472 u99 99) u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4749 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5580 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z6284,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z269,(R Z4899 u117 117),Z269,Z269⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5700,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),(R Z6508 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨Z453,(R (R Z5052 u78 78) u117 117),Z453,Z453⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5846 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2427 u43 43),Z6716,(R Z2427 u43 43),(R Z2427 u43 43)⟩,(R Z3986 u90 90)⟩,⟨⟨(R Z651 u69 69),(R (R Z5396 u90 90) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1694 65),Z6060,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R (R Z6992 u28 28) u95 95),Z2680,Z2680⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4795 u90 90) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R Z5628 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z6348,Z1957,Z1957⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7838 u108 108) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4950 u78 78) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z5741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R (R Z6554 u28 28) u108 108),Z2187,Z2187⟩,Z3446⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5266,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1430 91),(R Z5867 u127 127),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2490,(R Z6783 u28 28),Z2490,Z2490⟩,(R Z4071 u78 78)⟩,⟨⟨(R u7 Z720 7),(R (R Z5413 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z6112,Z1741,Z1741⟩,⟨Z2825,(R (R Z7156 u99 99) u116 116),Z2825,Z2825⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4843,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5647 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6404,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3231⟩,⟨⟨(R u7 Z339 7),(R (R Z4990 u78 78) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,Z5774,Z1197,Z1197⟩,⟨Z2261,(R Z6600 u95 95),Z2261,Z2261⟩,Z3546⟩,⟨⟨Z559,Z5310,Z559,Z559⟩,⟨(R (R Z1497 u94 94) u95 95),Z5978,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2560,(R (R Z6865 u99 99) u108 108),Z2560,Z2560⟩,(R Z4263 u90 90)⟩,⟨⟨Z772,Z5524,Z772,Z772⟩,⟨Z1761,Z6160,Z1761,Z1761⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7401 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4663⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,Z5681,Z1046,Z1046⟩,⟨(R u104 Z2073 104),(R Z6456 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3321⟩,⟨⟨(R u1 Z398 1),(R (R Z5020 u78 78) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R Z5828 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2345,(R Z6660 u108 108),Z2345,Z2345⟩,Z3651⟩,⟨⟨Z599,(R (R Z5359 u90 90) u117 117),Z599,Z599⟩,⟨Z1649,(R Z6016 u108 108),Z1649,Z1649⟩,⟨Z2629,(R Z6894 u99 99),Z2629,Z2629⟩,Z4414⟩,⟨⟨(R Z808 u78 78),Z5560,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1828,Z6212,Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z7505 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4774,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z5584,Z864,Z864⟩,⟨(R (R Z1921 u69 69) u117 117),Z6300,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),(R (R (R Z7780 u95 95) u99 99) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,(R (R Z4921 u78 78) u90 90),Z292,Z292⟩,⟨Z1103,(R (R Z5704 u117 117) u127 127),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6520 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z462,(R (R Z5204 u90 90) u117 117),Z462,Z462⟩,⟨(R u91 Z1370 91),Z5854,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2438 107),(R Z6741 u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4010⟩,⟨⟨Z663,(R Z5401 u90 90),Z663,Z663⟩,⟨Z1712,Z6072,Z1712,Z1712⟩,⟨Z2735,(R (R Z7020 u99 99) u116 116),Z2735,Z2735⟩,Z4495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5632,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z1963 104),Z6360,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z322 71),(R Z4969 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5750,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6566 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3488⟩,⟨⟨(R u107 Z526 107),Z5287,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1440 84),(R (R Z5871 u117 117) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2507,(R Z6835 u108 108),Z2507,Z2507⟩,(R Z4095 u78 78)⟩,⟨⟨(R u71 Z733 71),(R (R Z5417 u90 90) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,Z6120,Z1749,Z1749⟩,⟨Z2830,(R Z7244 u108 108),Z2830,Z2830⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4848 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z5651 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2057 104),Z6420,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z362 71),(R Z4997 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1206,(R Z5779 u117 117),Z1206,Z1206⟩,⟨Z2310,Z6620,Z2310,Z2310⟩,Z3609⟩,⟨⟨Z574,(R Z5333 u90 90),Z574,Z574⟩,⟨Z1562,Z5988,Z1562,Z1562⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6879 u108 108) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4291 u90 90)⟩,⟨⟨Z778,Z5530,Z778,Z778⟩,⟨Z1768,Z6168,Z1768,Z1768⟩,⟨Z2885,(R (R Z7444 u28 28) u95 95),Z2885,Z2885⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4886,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1054,Z5687,Z1054,Z1054⟩,⟨(R u104 Z2077 104),(R Z6468 u99 99),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3326⟩,⟨⟨(R u65 Z418 65),(R (R Z5035 u78 78) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,(R Z5832 u117 117),Z1232,Z1232⟩,⟨(R u126 Z2380 126),Z6672,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3727⟩,⟨⟨Z615,(R (R Z5369 u90 90) u117 117),Z615,Z615⟩,⟨(R (R Z1654 u94 94) u95 95),Z6026,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6899 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4431⟩,⟨⟨(R u1 Z814 1),Z5564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,Z6232,Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7616 u99 99) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z4719 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z5595,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,(R Z6316 u95 95),Z1931,Z1931⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7802 u99 99),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4929 u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R Z1123 u94 94),Z5712,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6532,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R Z488 u78 78),Z5227,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z5859 u117 117) u127 127),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨Z2461,(R Z6754 u28 28),Z2461,Z2461⟩,Z4030⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5405 u90 90),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1724,Z6080,Z1724,Z1724⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7089,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5639 u117 117),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u7 Z1990 7),(R Z6374 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z330 71),(R Z4976 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5766,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R (R Z6574 u95 95) u99 99),Z2253,Z2253⟩,Z3501⟩,⟨⟨Z546,(R Z5297 u127 127),Z546,Z546⟩,⟨Z1464,Z5958,Z1464,Z1464⟩,⟨(R u57 Z2524 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4111 u78 78)⟩,⟨⟨(R u71 Z746 71),Z5514,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R Z6130 u28 28),Z1753,Z1753⟩,⟨Z2840,(R (R Z7276 u99 99) u116 116),Z2840,Z2840⟩,Z4631⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5660,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2062 104),(R Z6434 u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z366 71),(R Z5002 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),(R Z5783 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6632 u99 99),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3632⟩,⟨⟨Z584,(R Z5344 u90 90),Z584,Z584⟩,⟨(R Z1574 u27 27),(R Z5996 u95 95),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2608 u116 116),Z6886,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4306 u90 90)⟩,⟨⟨Z783,Z5540,Z783,Z783⟩,⟨(R Z1790 u43 43),Z6188,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z7451 u28 28) u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4683⟩⟩,⟨⟨⟨Z189,Z4891,Z189,Z189⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5692 u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z2081 104),(R Z6486 u116 116),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R Z5042 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R Z5836 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2391 126),(R Z6700 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3800⟩,⟨⟨Z623,(R Z5376 u90 90),Z623,Z623⟩,⟨Z1659,Z6036,Z1659,Z1659⟩,⟨Z2667,Z6932,Z2667,Z2667⟩,Z4451⟩,⟨⟨(R u1 Z828 1),Z5570,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,Z6248,Z1873,Z1873⟩,⟨(R u121 Z2953 121),(R Z7696 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4731 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4743 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5577 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z6268 u99 99),Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4896,Z247,Z247⟩,⟨Z1079,(R Z5697 u127 127),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6500 u95 95),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3372⟩,⟨⟨Z440,(R Z5048 u78 78),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5842 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2417,(R Z6712 u116 116),Z2417,Z2417⟩,Z3868⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z5381 u90 90) u127 127),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u1 Z1677 1),Z6052,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2674,(R Z6964 u99 99),Z2674,Z2674⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4792 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z5615,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1951 104),Z6340,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R (R Z7828 u99 99) u108 108) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4946 u78 78) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,Z5736,Z1129,Z1129⟩,⟨(R Z2183 u108 108),(R (R Z6544 u28 28) u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3430⟩,⟨⟨Z493,Z5245,Z493,Z493⟩,⟨(R u91 Z1426 91),(R Z5864 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2482 104),(R Z6772 u99 99),(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R Z4055 u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z5410 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1737,Z6100,Z1737,Z1737⟩,⟨(R u126 Z2815 126),(R Z7136 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4836,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),Z5644,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),(R Z6394 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3228⟩,⟨⟨(R u7 Z335 7),(R Z4985 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5771,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,(R (R Z6594 u95 95) u116 116),Z2258,Z2258⟩,Z3521⟩,⟨⟨Z553,(R Z5307 u117 117),Z553,Z553⟩,⟨Z1490,Z5972,Z1490,Z1490⟩,⟨(R u121 Z2547 121),(R Z6856 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4239 u117 117)⟩,⟨⟨Z768,Z5519,Z768,Z768⟩,⟨Z1758,(R Z6142 u99 99),Z1758,Z1758⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7353 u28 28) u95 95),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4654⟩⟩,⟨⟨⟨Z141,Z4877,Z141,Z141⟩,⟨Z1032,Z5669,Z1032,Z1032⟩,⟨(R u104 Z2070 104),Z6448,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3318⟩,⟨⟨Z387,(R Z5015 u78 78),Z387,Z387⟩,⟨(R u84 Z1221 84),Z5821,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,(R (R Z6648 u99 99) u116 116),Z2336,Z2336⟩,Z3645⟩,⟨⟨(R Z596 u108 108),(R Z5356 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6006,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,(R Z6891 u28 28),Z2619,Z2619⟩,(R Z4405 u117 117)⟩,⟨⟨(R Z805 u78 78),Z5548,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1822,Z6204,Z1822,Z1822⟩,⟨(R Z2926 u116 116),(R Z7473 u99 99),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4750 u78 78) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5581 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z6288 u116 116),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7769 u95 95) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z270,Z4901,Z270,Z270⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5701 u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6510,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3384⟩,⟨⟨Z456,(R Z5054 u78 78),Z456,Z456⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5848 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2428 107),(R Z6721 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3999⟩,⟨⟨Z653,(R Z5397 u90 90),Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z6062 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2683,(R Z7000 u28 28),Z2683,Z2683⟩,Z4474⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4796 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,Z5629,Z917,Z917⟩,⟨Z1960,Z6352,Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7849 u108 108) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5744,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u108 108),(R Z6560 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3469⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5270,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u84 Z1437 84),(R Z5868 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u104 Z2495 104),(R Z6786 u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R Z4079 u78 78)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z6114,Z1743,Z1743⟩,⟨Z2826,(R Z7159 u108 108),Z2826,Z2826⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4844,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z5648 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2018 71),Z6408,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z340 7),(R Z4992 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,Z5776,Z1202,Z1202⟩,⟨Z2262,(R Z6602 u99 99),Z2262,Z2262⟩,Z3547⟩,⟨⟨Z561,(R Z5312 u127 127),Z561,Z561⟩,⟨(R Z1498 u94 94),Z5980,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2576,(R (R Z6867 u99 99) u116 116),Z2576,Z2576⟩,(R Z4271 u90 90)⟩,⟨⟨Z774,Z5525,Z774,Z774⟩,⟨Z1762,(R Z6162 u116 116),Z1762,Z1762⟩,⟨(R Z2876 u127 127),(R Z7419 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4665⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4882 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1047,Z5682,Z1047,Z1047⟩,⟨(R u104 Z2074 104),(R Z6458 u95 95),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3322⟩,⟨⟨(R u1 Z404 1),(R Z5029 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1226 84),Z5829,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2346,Z6664,Z2346,Z2346⟩,Z3663⟩,⟨⟨Z605,(R Z5360 u90 90),Z605,Z605⟩,⟨Z1651,Z6020,Z1651,Z1651⟩,⟨Z2632,Z6895,Z2632,Z2632⟩,(R Z4418 u127 127)⟩,⟨⟨Z809,Z5561,Z809,Z809⟩,⟨Z1832,Z6224,Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R Z7515 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4711 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4777,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,(R Z5585 u127 127),Z869,Z869⟩,⟨(R (R Z1922 u69 69) u117 117),Z6304,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3029 57),(R Z7797 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4923 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1105,Z5705,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6524,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨Z470,(R Z5206 u90 90),Z470,Z470⟩,⟨(R u91 Z1375 91),Z5855,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2440 107),(R Z6744 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4018⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5402 u90 90) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1714,(R Z6074 u99 99),Z1714,Z1714⟩,⟨Z2738,(R Z7021 u99 99),Z2738,Z2738⟩,Z4502⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4819,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z943 u27 27),Z5633,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1965 104),(R Z6364 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z327 71),(R Z4971 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5752 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R Z6568 u28 28),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,Z3489⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5290,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1447,(R Z5872 u127 127),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6840 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4098 u78 78)⟩,⟨⟨(R u71 Z736 71),Z5509,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z6124,Z1750,Z1750⟩,⟨Z2833,(R (R Z7253 u28 28) u108 108),Z2833,Z2833⟩,Z4622⟩⟩,⟨⟨⟨Z88,Z4856,Z88,Z88⟩,⟨(R u84 Z1017 84),(R Z5652 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z2058 104),(R Z6422 u99 99),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z363 71),(R Z4999 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z5780,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2313,(R Z6622 u116 116),Z2313,Z2313⟩,Z3610⟩,⟨⟨Z575,(R Z5334 u90 90),Z575,Z575⟩,⟨Z1563,(R Z5990 u28 28),Z1563,Z1563⟩,⟨Z2592,(R Z6880 u108 108),Z2592,Z2592⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z779,(R Z5531 u127 127),Z779,Z779⟩,⟨(R Z1787 u43 43),Z6172,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7445 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,Z4675⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4887,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1060,Z5688,Z1060,Z1060⟩,⟨(R u104 Z2078 104),Z6472,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3327⟩,⟨⟨(R u65 Z421 65),(R Z5036 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5833 u117 117),Z1235,Z1235⟩,⟨(R u126 Z2382 126),(R (R Z6694 u108 108) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3754⟩,⟨⟨Z618,(R Z5371 u90 90),Z618,Z618⟩,⟨(R (R Z1655 u94 94) u95 95),Z6028,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z6900,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,Z4437⟩,⟨⟨(R u1 Z817 1),(R Z5565 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1857 104),Z6236,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2950 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4783 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z5596,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6318,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7812 u108 108),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4934 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R Z1124 u94 94),Z5714,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6534 u28 28) u95 95),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5231 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5860,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6757 u99 99),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4031⟩,⟨⟨Z705,(R Z5406 u90 90),Z705,Z705⟩,⟨Z1726,Z6092,Z1726,Z1726⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7112,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z5640,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R Z6376 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z331 71),(R Z4977 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5767 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R (R Z6576 u95 95) u99 99),Z2254,Z2254⟩,Z3503⟩,⟨⟨Z547,(R Z5299 u117 117),Z547,Z547⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5960,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2525 57),(R Z6847 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4115 u78 78)⟩,⟨⟨(R u71 Z749 71),Z5515,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z6132 u28 28),Z1754,Z1754⟩,⟨Z2842,(R (R Z7288 u108 108) u116 116),Z2842,Z2842⟩,Z4641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5661,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2064 104),(R Z6436 u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5008 u78 78) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1215 84),(R Z5784 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6638 u99 99) u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨Z586,(R Z5346 u90 90),Z586,Z586⟩,⟨Z1577,Z5998,Z1577,Z1577⟩,⟨(R Z2610 u116 116),Z6887,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4307 u90 90)⟩,⟨⟨Z790,Z5543,Z790,Z790⟩,⟨(R Z1791 u43 43),Z6192,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u104 Z2912 104),(R (R Z7457 u95 95) u108 108),(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4892,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5693,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z2082 104),(R Z6488 u116 116),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z5044 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R Z5837 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,(R Z6702 u116 116),Z2401,Z2401⟩,Z3823⟩,⟨⟨Z625,(R Z5377 u90 90),Z625,Z625⟩,⟨(R u1 Z1663 1),Z6040,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z6936 u28 28),Z2668,Z2668⟩,(R Z4455 u117 117)⟩,⟨⟨(R u1 Z830 1),Z5572,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1874,Z6252,Z1874,Z1874⟩,⟨(R u121 Z2958 121),(R (R Z7714 u99 99) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4734 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4745 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5578,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z6272,Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,(R Z4897 u127 127),Z267,Z267⟩,⟨Z1082,(R Z5698 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z6504,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨Z446,(R Z5049 u78 78),Z446,Z446⟩,⟨(R u121 Z1280 121),Z5844,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u43 43),Z6713,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3895⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z5393 u90 90) u117 117),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u1 Z1678 1),Z6056,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2677,(R Z6975 u99 99),Z2677,Z2677⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4793 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z5625,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1952 104),(R Z6342 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z7830 u99 99) u116 116),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4947 u78 78) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5738,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u108 108),(R Z6546 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3443⟩,⟨⟨(R Z514 u27 27),Z5248,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R (R Z5865 u117 117) u127 127),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u104 Z2488 104),Z6779,(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z5411 u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,Z6104,Z1739,Z1739⟩,⟨(R u126 Z2816 126),(R (R Z7141 u95 95) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5645,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6398,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3229⟩,⟨⟨(R u7 Z336 7),(R (R Z4987 u78 78) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1177 u95 95),Z5772,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2259,(R (R Z6596 u95 95) u116 116),Z2259,Z2259⟩,Z3524⟩,⟨⟨Z555,(R Z5308 u117 117),Z555,Z555⟩,⟨(R (R Z1495 u94 94) u95 95),Z5974,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u121 Z2548 121),(R Z6859 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4246⟩,⟨⟨Z770,(R Z5520 u127 127),Z770,Z770⟩,⟨Z1759,(R Z6144 u99 99),Z1759,Z1759⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7370 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4655⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4878,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,Z5670,Z1038,Z1038⟩,⟨(R u104 Z2071 104),Z6452,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3319⟩,⟨⟨(R u1 Z389 1),(R Z5016 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,Z5826,Z1223,Z1223⟩,⟨Z2342,(R Z6650 u99 99),Z2342,Z2342⟩,Z3647⟩,⟨⟨(R Z597 u108 108),(R Z5357 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6008,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,(R Z6892 u95 95),Z2620,Z2620⟩,(R Z4407 u117 117)⟩,⟨⟨(R Z806 u78 78),Z5549,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1826,(R Z6206 u99 99),Z1826,Z1826⟩,⟨(R u57 Z2939 57),(R (R Z7484 u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4768 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5582 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u69 69),Z6292,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7772 u95 95) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z271,(R Z4902 u127 127),Z271,Z271⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5702 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6512,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3385⟩,⟨⟨Z457,(R (R Z5056 u78 78) u127 127),Z457,Z457⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5850,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2432 107),(R Z6724 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4002⟩,⟨⟨Z654,(R Z5398 u90 90),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z6064 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2689 u20 20),(R Z7009 u99 99),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4486⟩⟩,⟨⟨⟨Z35,(R Z4797 u90 90),Z35,Z35⟩,⟨(R (R Z938 u20 20) u27 27),Z5630,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u104 Z1961 104),Z6356,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7851 u108 108) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4966 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5745,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2228 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3471⟩,⟨⟨(R u91 Z522 91),Z5275,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u84 Z1438 84),(R Z5869 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2500 104),(R Z6789 u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R Z4082 u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z5415 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z6116,Z1744,Z1744⟩,⟨Z2827,(R (R Z7168 u108 108) u116 116),Z2827,Z2827⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4846,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R (R Z5649 u117 117) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R Z6414 u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z342 7),(R Z4994 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z5777,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2267 u43 43),(R Z6604 u99 99),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3548⟩,⟨⟨Z564,(R Z5330 u90 90),Z564,Z564⟩,⟨Z1556,Z5984,Z1556,Z1556⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6870 u108 108),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4274 u90 90)⟩,⟨⟨Z775,Z5526,Z775,Z775⟩,⟨Z1763,(R Z6164 u116 116),Z1763,Z1763⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7430 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4666⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4883,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,Z5684,Z1049,Z1049⟩,⟨(R u104 Z2075 104),(R Z6460 u95 95),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3323⟩,⟨⟨(R u1 Z405 1),(R Z5033 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1227 84),Z5830,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2347,(R Z6666 u116 116),Z2347,Z2347⟩,Z3668⟩,⟨⟨Z606,(R Z5361 u90 90),Z606,Z606⟩,⟨Z1652,(R Z6022 u116 116),Z1652,Z1652⟩,⟨Z2652,(R Z6897 u108 108),Z2652,Z2652⟩,Z4422⟩,⟨⟨(R Z810 u78 78),(R Z5562 u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1833,(R Z6226 u116 116),Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z7605 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4713 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R Z5586 u127 127),Z881,Z881⟩,⟨(R (R Z1923 u69 69) u117 117),Z6308,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3071,(R (R Z7799 u99 99) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4925 u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1108,(R Z5706 u127 127),Z1108,Z1108⟩,⟨Z2136,(R Z6526 u116 116),Z2136,Z2136⟩,Z3412⟩,⟨⟨Z481,Z5222,Z481,Z481⟩,⟨(R u91 Z1381 91),(R Z5856 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2451 u127 127),(R Z6746 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4022⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5403 u90 90),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1717,(R Z6076 u99 99),Z1717,Z1717⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7054,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5636,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1975,(R Z6368 u95 95),Z1975,Z1975⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z328 71),(R Z4972 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5763,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R Z6570 u95 95),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,Z3498⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5291 u127 127),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1459,Z5954,Z1459,Z1459⟩,⟨(R u57 Z2512 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4103 u78 78)⟩,⟨⟨(R u71 Z740 71),Z5510,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z6126,Z1751,Z1751⟩,⟨Z2836,(R Z7265 u99 99),Z2836,Z2836⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4857,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5657,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2059 104),(R Z6424 u99 99),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5000 u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1209 84),Z5781,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6624 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3611⟩,⟨⟨Z578,(R (R Z5336 u90 90) u117 117),Z578,Z578⟩,⟨Z1568,(R Z5992 u28 28),Z1568,Z1568⟩,⟨Z2596,Z6884,Z2596,Z2596⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z780,Z5534,Z780,Z780⟩,⟨Z1788,Z6176,Z1788,Z1788⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7446 u28 28) u99 99),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4888 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u69 69),Z5690,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2079 104),(R Z6480 u108 108),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3328⟩,⟨⟨(R u65 Z422 65),(R Z5037 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5834 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),(R (R Z6696 u108 108) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3755⟩,⟨⟨Z620,(R (R Z5372 u90 90) u127 127),Z620,Z620⟩,⟨(R (R Z1656 u94 94) u95 95),Z6030,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6910 u99 99),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,Z4439⟩,⟨⟨(R u1 Z819 1),Z5566,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z6240,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2951 121),(R Z7636 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4785 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R Z5597 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6320,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7813 u108 108) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4935 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),Z5715,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6536 u28 28) u95 95),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R Z490 u90 90),Z5233,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z5861 u127 127),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6760 u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4038⟩,⟨⟨(R u7 Z707 7),(R (R Z5407 u90 90) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6094 u116 116),Z1729,Z1729⟩,⟨(R u126 Z2809 126),Z7122,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5641,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u7 Z1993 7),Z6378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4978 u78 78) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5768,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,(R Z6580 u95 95),Z2255,Z2255⟩,Z3505⟩,⟨⟨Z548,Z5301,Z548,Z548⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5962,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z6848 u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R Z754 u95 95),Z5516,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1755,(R Z6134 u95 95),Z1755,Z1755⟩,⟨Z2850,Z7293,Z2850,Z2850⟩,Z4643⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4865,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5665,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2067 104),Z6440,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z368 71),(R Z5010 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,Z5786,Z1217,Z1217⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R Z6640 u99 99) u108 108),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3635⟩,⟨⟨Z589,(R (R Z5348 u90 90) u117 117),Z589,Z589⟩,⟨(R Z1579 u27 27),Z6000,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2611,Z6888,Z2611,Z2611⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z791,Z5544,Z791,Z791⟩,⟨Z1818,(R Z6196 u28 28),Z1818,Z1818⟩,⟨(R u104 Z2914 104),Z7467,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4893 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5694 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2083,Z6492,Z2083,Z2083⟩,Z3355⟩,⟨⟨(R u65 Z430 65),(R Z5045 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5838,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2404,(R Z6704 u116 116),Z2404,Z2404⟩,Z3824⟩,⟨⟨Z641,(R (R Z5378 u90 90) u117 117),Z641,Z641⟩,⟨(R u1 Z1666 1),Z6044,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6938,Z2669,Z2669⟩,Z4457⟩,⟨⟨(R u65 Z840 65),(R Z5573 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,(R Z6256 u28 28),Z1876,Z1876⟩,⟨(R u121 Z2959 121),(R (R Z7716 u99 99) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4737 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29211 ok29211)
