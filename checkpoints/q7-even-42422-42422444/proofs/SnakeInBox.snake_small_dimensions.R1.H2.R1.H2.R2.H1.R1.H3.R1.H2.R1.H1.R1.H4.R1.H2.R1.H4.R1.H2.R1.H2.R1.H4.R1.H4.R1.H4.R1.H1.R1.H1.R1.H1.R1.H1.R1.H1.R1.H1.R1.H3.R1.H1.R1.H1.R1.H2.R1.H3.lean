import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29432 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112159514787898) (lf 972891881070067792) (lf 155653)) (node (lf 95668988559498) (lf 8412670155297269645356) (lf 95668988559498) (lf 95668988559498)) (node (lf 51133264076869) (lf 1026943867054456918) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800663) (lf 7010501415318493364236) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980775231620) (lf 7527046286976412385308) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 119852807929908) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066955) (lf 1103463281961631756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7010555462912068419604) (lf 3178765) (lf 3178765))) (node (node (lf 2214780949) (lf 85770363387932) (lf 2214780949) (lf 2214780949)) (node (lf 1153027620096901296) (lf 15435874362) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731139264549) (lf 16845832224) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375425) (lf 101166075904032) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 116554004594728) (lf 1335331) (lf 1335331)) (node (lf 59928820162635) (lf 954875276960628812) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288176133265261609002) (lf 138003608223812) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3162479) (lf 8191327236412815376420) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 1026930672914726923) (lf 999903577189695550) (lf 1597587)) (node (lf 130304007577771) (lf 1008900882987483180) (lf 130304007577771) (lf 130304007577771)) (node (lf 65427317907527) (lf 136347898544214) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360888) (lf 8191120057635816423436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187857) (lf 85769020932124) (lf 1187857) (lf 1187857)) (node (lf 16577454265) (lf 125352782102580) (lf 16577454265) (lf 16577454265)) (node (lf 6241755165) (lf 1103464382010146836) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 936830091722784788) (lf 3522841) (lf 3522841))) (node (node (lf 8043492070650799079562) (lf 126454307012636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 112163071557696) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 1130517866685792292) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 1044939574134423584) (lf 3408201) (lf 3408201))) (node (node (lf 12013887651) (lf 1035951066443415592) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 981896877409255500) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 1103503968455868496) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 999900283486847014) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 704523) (lf 1071984262045827140) (lf 319495)) (node (lf 7449485359) (lf 7114014772) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 8486529217773582450784) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 76970512121868) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 109958276907066) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123160269373598) (lf 1130488178931875862) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326247) (lf 8781388851895389683734) (lf 3326247) (lf 3326247))) (node (node (lf 103364630364300) (lf 1035922479140667432) (lf 103364630364300) (lf 103364630364300)) (node (lf 48933703852103) (lf 8486529200181396406336) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787996326) (lf 1130500274902138922) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490135) (lf 7969759141945038684196) (lf 3490135) (lf 3490135))) (node (node (lf 125355399856260) (lf 954857684640104492) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 13691240524) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007667) (lf 5534689831825006821388) (lf 1007667) (lf 1007667)) (node (lf 85765799510027) (lf 7969903260431649685546) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1155085) (lf 774704900767809564) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 981896874993221684) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930377) (lf 15435907174) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 972858889278324756) (lf 17249018049) (lf 17249018049))) (node (node (lf 5704491029) (lf 918820094346887196) (lf 5704491029) (lf 5704491029)) (node (lf 12953575583) (lf 704570) (lf 12953575583) (lf 12953575583)) (node (lf 123709958062288) (lf 138001058578458) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326257) (lf 7969849206241004863510) (lf 3326257) (lf 3326257))) (node (node (lf 14966579355) (lf 1008911876090232872) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 116561655005256) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608659657) (lf 1130534360165761072) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375461) (lf 999900283352629284) (lf 3375461) (lf 3375461))) (node (node (lf 57727649128485) (lf 8412580083304722071596) (lf 57727649128485) (lf 57727649128485)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 8781316788803793485836) (lf 2056371) (lf 2056371)) (node (lf 94563771711499) (lf 104465953226814) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 286739) (lf 119852807700491) (lf 1044953873154637912) (lf 286739)) (node (lf 24741897609229) (lf 1008900880974135340) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 1117015860944044118) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 8781388846397831544844) (lf 2023655) (lf 2023655))) (node (node (lf 81605370723245044590002182) (lf 8264916049926136627228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 8456421428) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868826) (lf 137998104789004) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162383) (lf 101165002424340) (lf 3162383) (lf 3162383))) (node (node (lf 153937533648916) (lf 119857237147676) (lf 153937533648916) (lf 153937533648916)) (node (lf 5033746499) (lf 8456585274) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280612) (lf 134704133701664) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 855780690384781344) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 116555346772008) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140421) (lf 116561923440716) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742821) (lf 138002668585030) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 8781650068370359042084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 1008918476045942860) (lf 8191327250706466537534) (lf 1409392645)) (node (lf 130304007577765) (lf 1026915281496997932) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 7453277316283856453644) (lf 2056315) (lf 2056315))) (node (node (lf 3288604689) (lf 864776894657544220) (lf 3288604689) (lf 3288604689)) (node (lf 12819161239) (lf 8456585268) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701915) (lf 137998641659924) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 85770363551772) (lf 1286173) (lf 1286173)) (node (lf 47833655337027) (lf 954868682575216704) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 1130534359360454692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 936859778536783904) (lf 3342667) (lf 3342667))) (node (node (lf 55528088969251) (lf 15301640232) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731147) (lf 123158993305676) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 1103503968992739416) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 7674701309857208188966) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13422952580) (lf 119853881704459) (lf 1044953867785797702) (lf 13422952580)) (node (lf 4228243495) (lf 918839882200645684) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1035951068054077536) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105533) (lf 1071933684510670860) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 8043681221830785957916) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 1008918473160097850) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 138001058545686) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7010555464011580047382) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 94566456066088) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874309) (lf 12885770304) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 1130514568553513002) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 792723698934480932) (lf 3473755) (lf 3473755))) (node (node (lf 56627600613411) (lf 1116987273641361452) (lf 56627600613411) (lf 56627600613411)) (node (lf 12396644407632502259728) (lf 1026937269984608340) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 6124985642184786214924) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 981870486713761803) (lf 972878686393663536) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 81000834017446539126980612) (lf 900805692213231644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 13690830900) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354006204616) (lf 16643981418) (lf 136354006204616) (lf 136354006204616)) (node (lf 3187075) (lf 7010501419716539875348) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 8412670146501176623132) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926223028272) (lf 1026940568519524410) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 101165404782618) (lf 3473717) (lf 3473717))) (node (node (lf 2214846493) (lf 954873077803057192) (lf 2214846493) (lf 2214846493)) (node (lf 99740291233317385788735498) (lf 1117002666804428872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542600) (lf 138003608961118) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 7674701308757696561188) (lf 3506533) (lf 3506533))) (node (node (lf 58826892337187) (lf 900814490588217388) (lf 58826892337187) (lf 58826892337187)) (node (lf 5839151171) (lf 9150611997831264501844) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 675616914617319436) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94566456066059) (lf 999903583229689918) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 1138821) (lf 475147) (lf 1071984267011932264) (lf 1138821)) (node (lf 59926403915789) (lf 1116987273641639980) (lf 59926403915789) (lf 59926403915789)) (node (lf 134154915848402) (lf 125352782102614) (lf 134154915848402) (lf 134154915848402)) (node (lf 1693419988264583256) (lf 8191102043237306908684) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695889) (lf 85765799706652) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 1026943867054456884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869909) (lf 1130500272888872972) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 999900282278887444) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1008892085552283676) (lf 50031738740763) (lf 50031738740763)) (node (lf 124258908455107) (lf 900825484362317888) (lf 124258908455107) (lf 124258908455107)) (node (lf 128108474425509) (lf 134705073340448) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227973) (lf 12348604448) (lf 3227973) (lf 3227973))) (node (node (lf 6644129827) (lf 123151745466408) (lf 6644129827) (lf 6644129827)) (node (lf 129756332400842) (lf 112157300277324) (lf 129756332400842) (lf 129756332400842)) (node (lf 7315693613) (lf 138004279394374) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 7010555472807673069606) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 118753161953348) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1116987273641803820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 1035947768177016922) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 855785093665898508) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 1008892084880883740) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675349635222) (lf 918839882200645690) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 138001058529300) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 8781587009179482718228) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 94561892663336) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 105561572687936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 137999849914406) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 1044953867785797664) (lf 3342673) (lf 3342673))) (node (node (lf 55528894308389) (lf 1117019159478976552) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448523) (lf 125358016593996) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 1130534362850115672) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506557) (lf 8560226090190170095654) (lf 3506557) (lf 3506557)))) (node (node (node (lf 106507) (lf 15033171979) (lf 8560262142076933308496) (lf 106507)) (node (lf 11879702695) (lf 1116998268757737524) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 15033417824) (lf 8120901717) (lf 8120901717)) (node (lf 1153058959936815292) (lf 7010438369321756573716) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013756563) (lf 7822338307344378200092) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 112158642372666) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1130525562327777302) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 101165136658454) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 426024) (lf 2080595991) (lf 2080595991)) (node (lf 12101532535098593321028) (lf 1116998269160849472) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 57731273269289) (lf 1130534359763107882) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342685) (lf 8560081973902582349860) (lf 3342685) (lf 3342685))) (node (node (lf 10847144907794593103878) (lf 918828887084318764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724066449) (lf 1117009263874195540) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251)) (node (lf 94560953106439) (lf 855780690921766960) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 95118293049477) (lf 981870486713860124) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 981901273039798324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133398212635) (lf 137998105485324) (lf 51133398212635) (lf 51133398212635)) (node (lf 3252619) (lf 7969732111551181389844) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 9150539909450900865052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 1117012562409111610) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1130531060154433562) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 765696603612069914) (lf 3391803) (lf 3391803))) (node (node (lf 6509830173) (lf 112155958018088) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030211084363) (lf 138001460543550) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424615) (lf 972867685371641892) (lf 3424615) (lf 3424615))) (node (node (lf 90067113590792198824411146) (lf 8043699245025388494892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 136353669906516) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 7010456379322219577356) (lf 958517) (lf 958517)) (node (lf 119852807651339) (lf 127555697705028) (lf 119852807651339) (lf 119852807651339))))) (node (node (node (node (lf 1204363) (lf 1116998268757737479) (lf 1044939574134472766) (lf 1204363)) (node (lf 11068532857727317475340) (lf 119858310889516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775721031) (lf 868438) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185273) (lf 765688907164893196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433759) (lf 85767678754844) (lf 1433759) (lf 1433759)) (node (lf 12416606375) (lf 1035953265466703924) (lf 12416606375) (lf 12416606375)) (node (lf 6510321741) (lf 1130514566540247052) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 7674701299961603538964) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 1026906484061798428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 9150485886046581620800) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099005867797004452) (lf 1130496975964553252) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227975) (lf 127555697704992) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 1008926169741606952) (lf 15235063971) (lf 15235063971)) (node (lf 129756332400780) (lf 8265123241897275113548) (lf 129756332400780) (lf 129756332400780)) (node (lf 15906480301) (lf 1130525565817438282) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 101166210400294) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 119852807929867) (lf 999913472794427460) (lf 10000375941)) (node (lf 1433647) (lf 1116987274044571692) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 119855224012890) (lf 5973401685) (lf 5973401685)) (node (lf 958557) (lf 855760899712466956) (lf 958557) (lf 958557))) (node (node (lf 14027202705) (lf 7822284264148849655836) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 105560230330426) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 1103500665894404116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 6272586621870053474326) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875768844) (lf 94563771711528) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996386) (lf 1130522264866586662) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490133) (lf 7674593222366639472676) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565637) (lf 1032232) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 13691076684) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 1130534363252768862) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 972878685991010346) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1155211) (lf 868363) (lf 8781695136252470034526) (lf 1155211)) (node (lf 12819226795) (lf 1026930672914726964) (lf 12819226795) (lf 12819226795)) (node (lf 8120901705) (lf 15301689444) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902529086) (lf 738671705165398036) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3556941843) (lf 8486421093999130017820) (lf 3556941843) (lf 3556941843)) (node (lf 69823216705583) (lf 14227767354) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179345) (lf 1130493676758532122) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 1044936278686892054) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 123151745237032) (lf 6375596055) (lf 6375596055)) (node (lf 15638143177) (lf 112163608428616) (lf 15638143177) (lf 15638143177)) (node (lf 66527500509225) (lf 1130517867491098672) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 101166076182564) (lf 3440993) (lf 3440993))) (node (node (lf 126455515504802) (lf 11543199788) (lf 126455515504802) (lf 126455515504802)) (node (lf 941365585509941392) (lf 9150566961834990714964) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635)) (node (lf 116553870016523) (lf 8191210149419573297200) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 6346382602072256233604) (lf 10469310492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 116555346772020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 138002266234954) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 7969741118750436147220) (lf 3350935) (lf 3350935))) (node (node (lf 5838725143) (lf 1026906483659030556) (lf 5838725143) (lf 5838725143)) (node (lf 9445602264933595545776) (lf 123153758814266) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 137999849668640) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8781415875692177211418) (lf 3522875) (lf 3522875))) (node (node (lf 4362346513) (lf 112157300195368) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 126457259802696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076801067) (lf 1130525565012131902) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 7969930278730879074340) (lf 3391851) (lf 3391851))) (node (node (lf 783720904639398026) (lf 112161729380396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 119853881704534) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 909804095509102604) (lf 8523817079) (lf 8523817079)) (node (lf 1138740) (lf 127555697705030) (lf 1138740) (lf 1138740)))))) (node (node (node (node (node (lf 155659) (lf 116553870163979) (lf 999913478834339920) (lf 155659)) (node (lf 1417261) (lf 954857686116761644) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1035951066443415638) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 7453223273088327909388) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 7822194192156302082076) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 125351037157428) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 666609718919331852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149))) (node (node (lf 5972877333) (lf 8265123215508996046876) (lf 5972877333) (lf 5972877333)) (node (lf 1597507) (lf 126452293746746) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 138001460477984) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 972867685371379744) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 981901273039798312) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 8265096220299510841420) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 134705744511044) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 8560262117887677497380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 112155958018059) (lf 1044939574134489150) (lf 1597603)) (node (lf 95119232770189) (lf 1026915280154820652) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 8412724223781565628506) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 8560054939110678544396) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214731789) (lf 10469408796) (lf 2214731789) (lf 2214731789)) (node (lf 12416508055) (lf 15435874356) (lf 12416508055) (lf 12416508055)) (node (lf 105180088500219139439820828) (lf 1103466581033435156) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3162395) (lf 1044916484390289428) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615114) (lf 1035913684658733084) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 97926090784102505085681668) (lf 9150503900445091135552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1103500666968145956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 118753161936928) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 15033172008) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 8412724216084984234060) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 1130525566220091472) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 1071957877524906022) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 8456421387) (lf 972891874627551302) (lf 581639)) (node (lf 3154468903) (lf 475188) (lf 3154468903) (lf 3154468903)) (node (lf 5973401673) (lf 125359358771296) (lf 5973401673) (lf 5973401673)) (node (lf 2056381) (lf 1071933684510654476) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 864776898818342940) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 13422362682) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008928926708908190) (lf 134700240994326) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375401) (lf 828753600967917590) (lf 3375401) (lf 3375401))) (node (node (lf 846763051944411276) (lf 94565113888808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874311) (lf 125357211287616) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846502) (lf 1130507971483648042) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 8560054952304818077732) (lf 3359067) (lf 3359067))) (node (node (lf 1026915284114751620) (lf 1008900880973856812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395921) (lf 1117004866230616140) (lf 53331750395921) (lf 53331750395921)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091)) (node (lf 85771235573788) (lf 855785096081817648) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 42334217805837) (lf 85765396955164) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 1008918473160097844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117015867454554312) (lf 136354877866086) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248821441) (lf 6272631656766815633428) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704687637) (lf 954848888681562140) (lf 5704687637) (lf 5704687637)) (node (lf 105565935485086) (lf 136347495612474) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668568) (lf 1130507970409906202) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375413) (lf 8191210135125922136086) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 1026926274868150312) (lf 12819095703) (lf 12819095703)) (node (lf 58829979607107) (lf 9150539933640156676168) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835915977) (lf 134704671424600) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 1071957877390688292) (lf 3391845) (lf 3391845))) (node (node (lf 1333122667058085924) (lf 105564659515436) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6107603027) (lf 1008922873220038740) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 6124994649384040972300) (lf 1859795) (lf 1859795)) (node (lf 981879282806915083) (lf 104465953243198) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 548883) (lf 123151745236999) (lf 1071975470918910040) (lf 548883)) (node (lf 26941055082509) (lf 1035922479141011500) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 123153758814294) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 8412490002516081475612) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 1008926169741606964) (lf 1466531) (lf 1466531)) (node (lf 1126021967331803290) (lf 1130493675819008012) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 101165002440724) (lf 3211535) (lf 3211535))) (node (node (lf 153937533730836) (lf 9150566931048665137180) (lf 153937533730836) (lf 153937533730836)) (node (lf 5570617411) (lf 16643981370) (lf 5570617411) (lf 5570617411)) (node (lf 107598678058756990325784612) (lf 138002668584992) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3547567) (lf 936845484885409824) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 14227767336) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 954875279644983372) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 134704670638150) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 8781695104366632828964) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 13690830859) (lf 8560262132181328658494) (lf 2483134469)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 9150593986731289870426) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 7969786150348663422988) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 918820090991296540) (lf 5436088337) (lf 5436088337)) (node (lf 855785096216887446) (lf 16643981364) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825498701911) (lf 1103472078591655956) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 7969930269934786052116) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 47834058006599) (lf 1008911876090413120) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 1130496976098770982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 972891874627551264) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275619) (lf 1117018059967332392) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 9150593979034708475980) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 1103509466550960216) (lf 16040902830) (lf 16040902830)) (node (lf 3416479) (lf 7969849215037097885734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1638532) (lf 119856096428122) (lf 1044957166320730182) (lf 1638532)) (node (lf 7449468967) (lf 1026926274868150324) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 15033253984) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 8781650055176219508748) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 8412616103305648078876) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 112157300195386) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 1130507970141470742) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 8560081966206000955414) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 105557411659816) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745221) (lf 105561572851776) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498665) (lf 1130517867088445482) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 792723699068698660) (lf 3490139) (lf 3490139))) (node (node (lf 10846892702916925472774) (lf 94566456131628) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912858317001) (lf 1035944469373567060) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023669) (lf 6272559594774731063308) (lf 2023669) (lf 2023669)) (node (lf 85769020735495) (lf 999900284157935664) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 95118293082253) (lf 918820090991149084) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416572945) (lf 1117004865827602484) (lf 35737416572945) (lf 35737416572945)) (node (lf 136354476007624) (lf 1032298) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 738671707312914452) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 8486457122796149047324) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028256) (lf 1035947767908483130) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 1130517866014703642) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 855768595756744730) (lf 3506485) (lf 3506485))) (node (node (lf 35736342749213) (lf 1026930672914726952) (lf 35736342749213) (lf 35736342749213)) (node (lf 120410416455883) (lf 119860189937736) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 138004682702958) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 7969849213937586257956) (lf 3539301) (lf 3539301))) (node (node (lf 58827831877675) (lf 109962706092076) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 126458065109076) (lf 5839151123) (lf 5839151123)) (node (lf 991349) (lf 8781325796003048243212) (lf 991349) (lf 991349)) (node (lf 3892740107) (lf 1044939579503476798) (lf 3892740107) (lf 3892740107))))) (node (node (node (node (lf 1204357) (lf 1138746) (lf 104458302816318) (lf 1204357)) (node (lf 11068262641749675245580) (lf 94566456410156) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098997070630109332) (lf 15435874390) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988130267224) (lf 828755799320117260) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302667) (lf 864776894657495068) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 15033172020) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869901) (lf 1103486371706159116) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 1071957876316946452) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 123155772080156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530236715075) (lf 8265042170506912530496) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132901) (lf 138003608223776) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342661) (lf 114361557975072) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 704552) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260748) (lf 13690912844) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315497005) (lf 138004682096710) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 7674638259462424887334) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 1117009265149542484) (lf 122052099489860) (lf 1155205)) (node (lf 8707709976289488486540) (lf 94566456573996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348821) (lf 126458467762266) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 936849886958714892) (lf 2056411) (lf 2056411))) (node (node (lf 14026940557) (lf 85769020981276) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287171734) (lf 954868679756480570) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364418639) (lf 134700107071508) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 8560262109091584475156) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 864785690750451752) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 8265123235300205346880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 137999849930790) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391829) (lf 1044957166320730144) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 868392) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 9150611993433217990732) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 1103509466953613406) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539325) (lf 828759099868315690) (lf 3539325) (lf 3539325)))) (node (node (node (lf 221195) (lf 15301640203) (lf 8560289163674697580624) (lf 221195)) (node (lf 12819243183) (lf 105561572507700) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 1117015861346893920) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975227967) (lf 7674521155976508391444) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161240211) (lf 918820091662532636) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 981901273039798330) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 1103509462121775126) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 936849887629803542) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 136347495333928) (lf 4228112411) (lf 4228112411)) (node (lf 128107668971721) (lf 7822338331533634011208) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738633) (lf 1130507971886301232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 8781442902787499622436) (lf 3277151) (lf 3277151))) (node (node (lf 11745419427) (lf 954857684640153644) (lf 11745419427) (lf 11745419427)) (node (lf 123709085556881) (lf 116556688965716) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 666609715228344332) (lf 2007219) (lf 2007219)) (node (lf 94560953106443) (lf 7453340386469849055280) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 112710479093893) (lf 1008892084880736284) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681310224) (lf 1008922871206674484) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909840411) (lf 137999716098084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))) (node (node (lf 116558702747780) (lf 954848891365916700) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115557171377) (lf 119855223881786) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 1130534358689366042) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 765696603746287642) (lf 3440955) (lf 3440955))) (node (node (lf 35736342732817) (lf 981896874993221672) (lf 35736342732817) (lf 35736342732817)) (node (lf 927853687049044106) (lf 8486529204579442917448) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030211084331) (lf 1130514569895690302) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457383) (lf 1071946878650187812) (lf 3457383) (lf 3457383))) (node (node (lf 90068884478223274941366282) (lf 8265060173910305767468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 14228111444) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 7453178237092054122508) (lf 2040053) (lf 2040053)) (node (lf 125351036878859) (lf 130854232637508) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 1335435) (lf 105561572507655) (lf 1071961172301348926) (lf 1335435)) (node (lf 11068532859376786243596) (lf 8412724198492798189612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232775720983) (lf 8456585302) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956054201) (lf 7453250294686092181516) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695903) (lf 981870486713958428) (lf 1695903) (lf 1695903)) (node (lf 12416606359) (lf 125351439925300) (lf 12416606359) (lf 12416606359)) (node (lf 6510321693) (lf 1130525561656688652) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 7969849205141493235732) (lf 3408153) (lf 3408153))) (node (node (lf 120407194837147) (lf 125354795368476) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 7822338327135587500096) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260004) (lf 1130507971080994852) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260743) (lf 104458168549408) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 119853881704488) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 8486484170782192386124) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1130531063375659082) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 123151745466379) (lf 1044949469739221060) (lf 11074117765)) (node (lf 3288719403) (lf 105557411708980) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 136354072559706) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 7453340366678639755276) (lf 893021) (lf 893021))) (node (node (lf 1204243) (lf 8043645193033766928412) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 12885426234) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195679) (lf 1103509461987557396) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 1044917583901622294) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 981879282806915112) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 1130525563401519142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539285) (lf 6494019616045590200356) (lf 3539285) (lf 3539285))) (node (node (lf 94569074278532) (lf 136347898544168) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1117004865827848268) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 1071984262515638376) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 855777392252665898) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1269899) (lf 16643981319) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 13422362676) (lf 16040452267) (lf 16040452267)) (node (lf 123709622493385) (lf 125352782151780) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 101165002129428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5704425491) (lf 918820093004709916) (lf 5704425491) (lf 5704425491)) (node (lf 69823216705567) (lf 116556688949306) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490649) (lf 1130494776270176282) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244337) (lf 855766397136388118) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 7114014760) (lf 6375858207) (lf 6375858207)) (node (lf 127557846040777) (lf 954873077937373256) (lf 127557846040777) (lf 127557846040777)) (node (lf 13282128667113555558440) (lf 1103500667773452336) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 909828290805055524) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663461) (lf 1116987273641410604) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229322158224) (lf 8412724220483030745172) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 7969660049559096819724) (lf 2023603) (lf 2023603)) (node (lf 327691) (lf 8560145030894435418160) (lf 327691) (lf 327691)))) (node (node (node (lf 7526974222789667537028) (lf 1116978477548240924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995961004) (lf 14227767348) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357895706) (lf 138003608412254) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 6494019607249497178132) (lf 3449251) (lf 3449251))) (node (node (lf 10256777031044682629126) (lf 85769021210652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620231151800) (lf 125351439925306) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 138000118136864) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7010555466210603302938) (lf 3277119) (lf 3277119))) (node (node (lf 6509830161) (lf 13690830888) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 13422641224) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 1130531062570352702) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 8191291207615796346916) (lf 3441003) (lf 3441003))) (node (node (lf 783720904639398026) (lf 9150503889449974857772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972369477) (lf 14630469718) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 936825693675978764) (lf 8121147495) (lf 8121147495)) (node (lf 136348770959412) (lf 130854232637510) (lf 136348770959412) (lf 136348770959412)))))) (node (node (node (node (node (lf 286731) (lf 5771837447) (lf 1044949475108126800) (lf 286731)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 123152416637014) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 7969732107153134878732) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 774704903586414620) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 704564) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 1130484879725854732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8560081965106489327636) (lf 3244301) (lf 3244301))) (node (node (lf 5972959255) (lf 8412697168098940895260) (lf 5972959255) (lf 5972959255)) (node (lf 4765294659) (lf 868410) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 16844898336) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 101166210138144) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 51132458688581) (lf 8486457149184428113996) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176132714901618730) (lf 138004682096708) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3309935) (lf 8781623046772594769956) (lf 3309935) (lf 3309935)))) (node (node (node (lf 873787397950750852) (lf 981896874993221643) (lf 7969930293024530235454) (lf 873787397950750852)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 8486511200076538052698) (lf 65426780905495) (lf 65426780905495)) (node (lf 9187586568371679461560) (lf 828759097855049740) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288473613) (lf 1116978477548339228) (lf 3288473613) (lf 3288473613)) (node (lf 16577405095) (lf 868404) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 936830091722801172) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 10469851164) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97926681079912863791333380) (lf 918839885556187200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1103509463061299236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 122052099473440) (lf 3244363) (lf 3244363))) (node (node (lf 8338730055520019054755) (lf 1117015860944044072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 8486511192379956658252) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 1103509466014089296) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 855775193229410342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1179780) (lf 1008926172627337306) (lf 999913472794427462) (lf 1179780)) (node (lf 4228243499) (lf 136347495383092) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 9150612004428334268512) (lf 8120901719) (lf 8120901719)) (node (lf 2105589) (lf 972854491232124940) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 7527172387765978988572) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 112155958018106) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123160269275294) (lf 1130494776001740822) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 7010510428015306260502) (lf 3408169) (lf 3408169))) (node (node (lf 103364630315148) (lf 11543085096) (lf 103364630315148) (lf 103364630315148)) (node (lf 57730333745223) (lf 1026926276613275712) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 138000118349866) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 828759099465662500) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642884) (lf 94565113954348) (lf 125355869642884) (lf 125355869642884)) (node (lf 101553310987325458780586000) (lf 981901273039814740) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 666609712812425228) (lf 811059) (lf 811059)) (node (lf 954848888546885639) (lf 101166881472560) (lf 954848888546885639) (lf 954848888546885639)))) (node (node (node (lf 80999653353768227677749252) (lf 85765799608348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1035940071326974004) (lf 1450033) (lf 1450033)) (node (lf 123159866671304) (lf 15436071014) (lf 123159866671304) (lf 123159866671304)) (node (lf 141303889002688) (lf 6493992585651732906004) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 46732801187861) (lf 8043735265026314502172) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 8456421434) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 137999044608026) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391797) (lf 8560145016600784257046) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 12885426216) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 1008916274136924232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899593) (lf 118759604838488) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 855774093717782564) (lf 3424613) (lf 3424613))) (node (node (lf 1333122667527872548) (lf 9150449846254446313516) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 5704933395) (lf 8486529211176512684116) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763)) (node (lf 11543085063) (lf 936853188446388286) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 548899) (lf 7114014727) (lf 1044957171689521246) (lf 548899)) (node (lf 59926672416805) (lf 94565114232876) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726246480931749908) (lf 15301640278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 7010510422517748121612) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302673) (lf 774704904928591900) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 14630469684) (lf 1466515) (lf 1466515)) (node (lf 1126020317460381850) (lf 1130494775330652172) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244303) (lf 936849887495585812) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 981870489130188828) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1032250) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 134704670638112) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 104465953177632) (lf 3178821) (lf 3178821))) (node (node (lf 6644097059) (lf 1117009263874179112) (lf 6644097059) (lf 6644097059)) (node (lf 51132458639373) (lf 981896874993303628) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742765) (lf 138003608223814) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 828755801064947750) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 1117004867103031372) (lf 8560289153779092930622) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 1035922480751755308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215052822) (lf 1008926171754922074) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007723) (lf 8560081960708442816524) (lf 1007723) (lf 1007723))) (node (node (lf 5436219409) (lf 954848888547131420) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270054) (lf 1032244) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701903) (lf 1130494775867523092) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440925) (lf 8191291198819703324692) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 10470015004) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 12885606464) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 1130500274633703462) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211601) (lf 999913472794427424) (lf 3211601) (lf 3211601))) (node (node (lf 29140078370853) (lf 125352782102568) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 1008918475173527628) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 1044953869060997208) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441021) (lf 8191210143922015158310) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1638544) (lf 14630469639) (lf 8781650089261079969866) (lf 1638544)) (node (lf 7449600047) (lf 105560230330420) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 1117015860944126048) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 8781695091172493295628) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 8486403079600620503068) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 13690830906) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 855785094336987158) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 116553870114856) (lf 4228128799) (lf 4228128799)) (node (lf 57730333810761) (lf 136352327729216) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 1130525563669954602) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 7674638258362913259556) (lf 3539291) (lf 3539291))) (node (node (lf 88859811084653856798556166) (lf 864785690750566444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085573321) (lf 116555346788436) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056437) (lf 6493920523659648335884) (lf 2056437) (lf 2056437)) (node (lf 10469212167) (lf 1044936280431722544) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 112710479126669) (lf 954848888546983964) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 112158642372660) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454554312) (lf 136347898544234) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3219847) (lf 738671707447132180) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747794) (lf 954848890023739420) (lf 116558702747794) (lf 116558702747794)) (node (lf 175926222913568) (lf 119853881704506) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 1130522264061280282) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 936833390257373210) (lf 3522869) (lf 3522869))) (node (node (lf 4362346527) (lf 13422362664) (lf 4362346527) (lf 4362346527)) (node (lf 120410282221763) (lf 8412724213885960978504) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 134702925643838) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359079) (lf 8191210142822503530532) (lf 3359079) (lf 3359079))) (node (node (lf 58827831894059) (lf 900814491930394668) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 14227947604) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 6272586616372495335436) (lf 958565) (lf 958565)) (node (lf 105557411659787) (lf 12348604484) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 1335429) (lf 136348770959418) (lf 936853181466968126) (lf 1335429)) (node (lf 11068532859376786292772) (lf 8265123224305089069100) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 134154714497172) (lf 1117019159478976598) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905775456441) (lf 7010528436916257636364) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433739) (lf 918820090991247388) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 1117015860944044084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869853) (lf 1130507969470382092) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 855765297624760340) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 9150593952646429409308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505150531) (lf 8412616123096857378880) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008067021611234) (lf 134705744511008) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3162439) (lf 118759604551712) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 136347495612456) (lf 11476967587) (lf 11476967587)) (node (lf 1062963875027697804) (lf 1117004865827684428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 1130517869235929162) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 855785095410728998) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1220741) (lf 116556688949255) (lf 127550328717380) (lf 1220741)) (node (lf 8707709974640019669132) (lf 136350985551916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106603593) (lf 1035947769519194202) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007725) (lf 1044936278015803404) (lf 1007725) (lf 1007725))) (node (node (lf 1450129) (lf 10469457948) (lf 1450129) (lf 1450129)) (node (lf 1107989973884518550) (lf 105558888153146) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364418591) (lf 1103496267847827476) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 8781623037976501747732) (lf 3277089) (lf 3277089))) (node (node (lf 10478164982626875818004) (lf 918828887084204072) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768226848774) (lf 119859653066816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 1130514568285077542) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 828753601907441700) (lf 3424597) (lf 3424597))) (node (node (lf 55528894275589) (lf 8456585256) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040730831) (lf 1026932873683042380) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 1130531064717836382) (lf 1007735) (lf 1007735)) (node (lf 3359103) (lf 7969786166841337839658) (lf 3359103) (lf 3359103)))) (node (node (node (lf 352267) (lf 125352782102539) (lf 8781695128555888640080) (lf 352267)) (node (lf 16040468655) (lf 918844280247222324) (lf 16040468655) (lf 16040468655)) (node (lf 6510288969) (lf 126459138850916) (lf 6510288969) (lf 6510288969)) (node (lf 69826438225983) (lf 828747003763834900) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 8043699236229295472668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956079) (lf 1035944469373550650) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517664) (lf 1130534358420930582) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522861) (lf 972878684648833046) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 8456142888) (lf 6375596059) (lf 6375596059)) (node (lf 14564335817) (lf 8043699260418551283784) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 138000521019440) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 855785095276511268) (lf 3318163) (lf 3318163))) (node (node (lf 15503515811) (lf 981879282807029804) (lf 15503515811) (lf 15503515811)) (node (lf 123709085524113) (lf 8412697198885266473044) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056439) (lf 666609715362562060) (lf 2056439) (lf 2056439)) (node (lf 94567328481320) (lf 7674701315354766327856) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 112711552835717) (lf 1026906483658653724) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 1026937269984591924) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 138000118751274) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 7010510426915794632724) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 981870486714236956) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 123152416636986) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 134701180551200) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 7453250302382673575962) (lf 3473723) (lf 3473723))) (node (node (lf 53328528777233) (lf 1008918473160097832) (lf 53328528777233) (lf 53328528777233)) (node (lf 981897982156300426) (lf 125357748158536) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 59930564976683) (lf 1130517868430622782) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309929) (lf 972867685371658276) (lf 3309929) (lf 3309929))) (node (node (lf 90068884532267570048622602) (lf 8412634126500250615852) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 1008926169741606998) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 101164465258508) (lf 2007269) (lf 2007269)) (node (lf 425991) (lf 118759604551750) (lf 425991) (lf 425991))))) (node (node (node (node (lf 1597579) (lf 918844280247222283) (lf 936853181466984510) (lf 1597579)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 16643981398) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 7674611223571009454092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695919) (lf 1008892084880834588) (lf 1695919) (lf 1695919)) (node (lf 12819308711) (lf 15301640244) (lf 12819308711) (lf 12819308711)) (node (lf 6241820749) (lf 1103509461450686476) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 8560145015501272629268) (lf 3424537) (lf 3424537))) (node (node (lf 120407060603027) (lf 9150611967044938924060) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 8265060184905422045248) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008067021611172) (lf 137999715696676) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293511) (lf 936853181466918944) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 981896876067078220) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 1130534361910591562) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 936849888703545382) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 125351037157387) (lf 1044953867785797700) (lf 11074183301)) (node (lf 3288719399) (lf 112155286782004) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 14630764634) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711434936395595868) (lf 7969849200743446724620) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812111379) (lf 8412580074508629049372) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 1116998268757737530) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 1130531059751780372) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260711) (lf 828752501456273430) (lf 3260711) (lf 3260711))) (node (node (lf 86321998758028) (lf 1008900880973791272) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964805) (lf 9150593972437638709312) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071984270166999206) (lf 1130531060959739942) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359063) (lf 828755800930730020) (lf 3359063) (lf 3359063))) (node (node (lf 125355869642914) (lf 864785690750517292) (lf 125355869642914) (lf 125355869642914)) (node (lf 1071978771065200842) (lf 112158642618444) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1007715) (lf 1103512766159634536) (lf 1007715) (lf 1007715)) (node (lf 3506559) (lf 855777392386883626) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 954875276826345524) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 136354743648356) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544365527102) (lf 855765297221861396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29139004465171) (lf 112160655638556) (lf 29139004465171) (lf 29139004465171)) (node (lf 11732417495893935505438) (lf 119852807929914) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345441489) (lf 1130496975293464602) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260721) (lf 855766397270605846) (lf 3260721) (lf 3260721))) (node (node (lf 10671579287) (lf 475176) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 13282196222757367775272) (lf 1130525564072607792) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3514795) (lf 936849888569327652) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 94566456180780) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229187940496) (lf 8486511196778003169364) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056419) (lf 8191020978444014092300) (lf 2056419) (lf 2056419)) (node (lf 94561892663307) (lf 8560226095687728234544) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 7527046280383705464964) (lf 774704901304713244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 1117009263874179124) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584816600607743361050) (lf 138004682154094) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 7453250299084138692628) (lf 3514795) (lf 3514795))) (node (node (lf 10671546515) (lf 10469687324) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231151792) (lf 15301640250) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1035953273856082082) (lf 138000520839200) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309887) (lf 936849887898239002) (lf 3309887) (lf 3309887))) (node (node (lf 6510092321) (lf 1117004865827602472) (lf 6510092321) (lf 6510092321)) (node (lf 44535388921925) (lf 136352864600136) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 1130534361105285182) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 8560226089090658467876) (lf 3457387) (lf 3457387))) (node (node (lf 95669055742090) (lf 918828890439909420) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132995624981) (lf 1117012562409111638) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 6493992581253686394892) (lf 8121147479) (lf 8121147479)) (node (lf 8456142859) (lf 936859785516154954) (lf 8456142859) (lf 8456142859)))))) (node (node (node (node (node (lf 548875) (lf 5771837451) (lf 999917876880851032) (lf 548875)) (node (lf 26941055131661) (lf 981879282807259180) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 15033172054) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040055) (lf 8560027917512914272268) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 8043555121041219354652) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 136347495612468) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868874) (lf 1130488178260787212) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 855785094202769428) (lf 3326221) (lf 3326221))) (node (node (lf 5972959253) (lf 8486484144393913319452) (lf 5972959253) (lf 5972959253)) (node (lf 5033730115) (lf 136347495776314) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 138002265882656) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506497) (lf 909820588183601184) (lf 3506497) (lf 3506497))) (node (node (lf 3422855203) (lf 1026937269984591912) (lf 3422855203) (lf 3422855203)) (node (lf 42336231399437) (lf 954875278302806092) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 138002265882694) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 8560289139485441769508) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 981896878281670732) (lf 8560226103384309628990) (lf 1089541)) (node (lf 130303739125901) (lf 9150611975841031946284) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 1008926170412744794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854496202495295672) (lf 7010555458514021908492) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5435957261) (lf 85770363109404) (lf 5435957261) (lf 5435957261)) (node (lf 16577405079) (lf 136347495776308) (lf 16577405079) (lf 16577405079)) (node (lf 53332690034775) (lf 134700106776596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 1044916484390305812) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 1116978477548781596) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 1071946879120293924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 118753161953312) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 123153758814248) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1008918473831350348) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 1130534362313244752) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375485) (lf 855775193363628070) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13422952580) (lf 1026940568519524363) (lf 1044949469739221062) (lf 13422952580)) (node (lf 7449468971) (lf 8456192052) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 126458870415456) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 999876089399001100) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 900805693153017884) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 981896874993221690) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610177917086) (lf 1130496975025029142) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457321) (lf 8781415873493153955862) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 48933703852101) (lf 126456722931776) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 138000118366250) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 7010555471708161441828) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 11543150636) (lf 1368103) (lf 1368103)) (node (lf 12396576851988690042896) (lf 1008922871206690900) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 6051198665889813790732) (lf 679987) (lf 679987)) (node (lf 954848888546885643) (lf 936849889374634032) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 81000833945388945089052676) (lf 864776894657396764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622121) (lf 112157300195380) (lf 35737416622121) (lf 35737416622121)) (node (lf 136354476007636) (lf 1117019159881777254) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 828752501322055700) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 8265096193911231774748) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356162593) (lf 1008926169741606970) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589619408) (lf 137999044624410) (lf 140752589619408) (lf 140752589619408)) (node (lf 3424565) (lf 8560289131788860375062) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 918844280247222312) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 13422477384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 138003206307928) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 855774093852000292) (lf 3457381) (lf 3457381))) (node (node (lf 1400875) (lf 900814489246040108) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 125358553464916) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7010438364923710062604) (lf 1728691) (lf 1728691)) (node (lf 11543085067) (lf 972881985465417790) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000506) (lf 1071978769453793374) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 11543429164) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400518164) (lf 1117018059967332438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583272) (lf 7453232280287582666764) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433745) (lf 9150359765465805717532) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 1117012562409111604) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321755) (lf 1130496974353940492) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 972878684514615316) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 8412724189696705167388) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 136347898544186) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304034852) (lf 118755510911008) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 12348588064) (lf 3195205) (lf 3195205))) (node (node (lf 3422904355) (lf 116556688949288) (lf 3422904355) (lf 3422904355)) (node (lf 114912724082829) (lf 1008918473160179788) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 134705744511046) (lf 7315693645) (lf 7315693645)) (node (lf 3424627) (lf 828759099599880230) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 981901273039798283) (lf 114354578571332) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 11543593004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038389123694614) (lf 125358956118106) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 8781442889593360089100) (lf 1007707) (lf 1007707))) (node (node (lf 1187981) (lf 981870486714007580) (lf 1187981) (lf 1187981)) (node (lf 1107989974287270038) (lf 136347898544180) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825498701855) (lf 1130496974890811412) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 8560226080294565445652) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521691) (lf 94561490010152) (lf 51129505521691) (lf 51129505521691)) (node (lf 98530627489893313900199942) (lf 1116998268757917760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 1130507971215212582) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244369) (lf 1044949469739221024) (lf 3244369) (lf 3244369))) (node (node (lf 55528357437477) (lf 15435874344) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1026932872340865100) (lf 7449862223) (lf 7449862223)) (node (lf 16040706222) (lf 1103512765085892696) (lf 16040706222) (lf 16040706222)) (node (lf 3473789) (lf 8560145025396877279270) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1138699) (lf 1117012563684425818) (lf 8781695125257353756746) (lf 1138699)) (node (lf 11879702699) (lf 12885426228) (lf 11879702699) (lf 11879702699)) (node (lf 5973385289) (lf 136354475212896) (lf 5973385289) (lf 5973385289)) (node (lf 1941693) (lf 6051207677487115059220) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 109961632350236) (lf 14161207443) (lf 14161207443)) (node (lf 105565801250972) (lf 1117004865827602490) (lf 105565801250972) (lf 105565801250972)) (node (lf 53332689952801) (lf 1103500666028621846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 101165136642070) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 123151745187880) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527527676485877828) (lf 12885934144) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 1130531061228175402) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178845) (lf 7969786163542802956324) (lf 3178845) (lf 3178845))) (node (node (lf 10847144907794660253702) (lf 900814488306401324) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 123709085556937) (lf 14227783764) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 828743704692031500) (lf 2007267) (lf 2007267)) (node (lf 10469212171) (lf 855780690787549232) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 112711552868493) (lf 85767678656540) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 116554004594740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 16644030584) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7674584206371291693076) (lf 3227907) (lf 3227907))) (node (node (lf 116558232961156) (lf 116558702215196) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421873) (lf 14630469690) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 1130525562596212762) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035))) (node (node (lf 4362346525) (lf 954875276826345512) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439491) (lf 123158724870216) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080077512) (lf 138001460527166) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408231) (lf 8560145024297365651492) (lf 3408231) (lf 3408231))) (node (node (lf 58827831861283) (lf 7822338316140471222316) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 116556689129556) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 828747003226963980) (lf 958549) (lf 958549)) (node (lf 5771788299) (lf 122058139484228) (lf 5771788299) (lf 5771788299))))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 972881979022803006) (lf 1597573)) (node (lf 11068532859376786292748) (lf 981879283881033772) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 134154915848340) (lf 126452293746774) (lf 134154915848340) (lf 134154915848340)) (node (lf 136905775325369) (lf 765688907030675468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 954848888547082268) (lf 1695883) (lf 1695883)) (node (lf 12819308723) (lf 123153758814260) (lf 12819308723) (lf 12819308723)) (node (lf 6510321749) (lf 137998105100300) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 855765297758978068) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 1008892086894460956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042021443) (lf 109964048269376) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 138004682096672) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 122058139484192) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 8456421416) (lf 12013838499) (lf 12013838499)) (node (lf 129756131049612) (lf 112158642454604) (lf 129756131049612) (lf 129756131049612)) (node (lf 15906676909) (lf 1130522267282505802) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 101166210383910) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1351813) (lf 119852807929863) (lf 972891874627551300) (lf 1351813)) (node (lf 8707709976289488437388) (lf 11543756844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882133) (lf 14630600794) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007709) (lf 855760899578249228) (lf 1007709) (lf 1007709))) (node (node (lf 1712273) (lf 7527136358968959959068) (lf 1712273) (lf 1712273)) (node (lf 16711688377) (lf 981890277923356730) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1130517865612050452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 8560289130689348747284) (lf 3162407) (lf 3162407))) (node (node (lf 10478164980977407000588) (lf 954857684640038952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768159698950) (lf 981890280339488832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 1130517866820010022) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 7010510435711887654948) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565667) (lf 16643981352) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 126457528238156) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 1071978764957499486) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 8560081977201117233194) (lf 3383707) (lf 3383707)))) (node (node (node (lf 614411) (lf 15435874315) (lf 8560289168072744091736) (lf 614411)) (node (lf 11745452199) (lf 954873077803057204) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 1035953267077333092) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902529118) (lf 7010456383720266088468) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 8265060165114212745244) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 116555346772026) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944727638820388896) (lf 137999044313114) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178801) (lf 999900282413105174) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 116553870164008) (lf 4228112407) (lf 4228112407)) (node (lf 15638077641) (lf 8265060189303468556360) (lf 15638077641) (lf 15638077641)) (node (lf 57731139051561) (lf 1130514568956166192) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408225) (lf 101166076166180) (lf 3408225) (lf 3408225))) (node (node (lf 15503581351) (lf 94565114003500) (lf 15503581351) (lf 15503581351)) (node (lf 1008921229322191048) (lf 119860995244116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023651) (lf 7453151215494289850380) (lf 2023651) (lf 2023651)) (node (lf 109955994943499) (lf 7969849220534656024624) (lf 109955994943499) (lf 109955994943499)))) (node (node (node (lf 112711552966797) (lf 85769020833820) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 1035944469373550644) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961290) (lf 138001460928574) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326211) (lf 7674593213570546450452) (lf 3326211) (lf 3326211))) (node (node (lf 5838659603) (lf 1008892084881113116) (lf 5838659603) (lf 5838659603)) (node (lf 869299194305118384) (lf 15033172026) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 137999715434528) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 7969759136447480545306) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293661) (lf 1026932871938015272) (lf 53330676293661) (lf 53330676293661)) (node (lf 981896882577490058) (lf 9150611991234194735176) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076801099) (lf 1103500668712976446) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 1071946878650204196) (lf 3359083) (lf 3359083))) (node (node (lf 90068884532267569981440010) (lf 918828889097732140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981901281160872082) (lf 1026940568519524438) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007253) (lf 855760899175350284) (lf 2007253) (lf 2007253)) (node (lf 425995) (lf 122058139484230) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1335443) (lf 954873077803057163) (lf 972881979022819390) (lf 1335443)) (node (lf 97318390292621) (lf 9150593961442522431532) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 1032278) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360920) (lf 7969759128750899150860) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 927837191354318986) (lf 1026906483658752028) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819308695) (lf 1117018059967332404) (lf 12819308695) (lf 12819308695)) (node (lf 6241820701) (lf 1130534357749841932) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 8781505944386189901844) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 1035913683316555804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 8412634137495366893632) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130514568150859812) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 972881979022753824) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 119860458373196) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 1103500669920936016) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 972878685722574886) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 7114244107) (lf 1044957166320730180) (lf 188423)) (node (lf 4228259887) (lf 116553870164020) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 1117012562812010586) (lf 6510288983) (lf 6510288983)) (node (lf 2105595) (lf 8560145011103226118156) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 864776897476165660) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 105561572507706) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 1130534358286712852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 7010501420816051503126) (lf 3309863) (lf 3309863))) (node (node (lf 103364630364308) (lf 1026915279751708712) (lf 103364630364308) (lf 103364630364308)) (node (lf 57729259987013) (lf 1008911878103760960) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108013067185963174) (lf 1130534359494672422) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424599) (lf 7010528450110397169700) (lf 3424599) (lf 3424599))) (node (node (lf 1026915284114751620) (lf 918828887084269612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 136353133035596) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 1130534363923857512) (lf 1007699) (lf 1007699)) (node (lf 3539327) (lf 7674701312056231444522) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1663115) (lf 1032203) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 112155958018100) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026697) (lf 15301853284) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018081) (lf 936830091722489876) (lf 17249018081) (lf 17249018081))) (node (node (lf 3557007381) (lf 9150503880653881835548) (lf 3557007381) (lf 3557007381)) (node (lf 12953575599) (lf 123151745466426) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564909264) (lf 1130500273828397082) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309873) (lf 7674701301061115166742) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 136347495383080) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 1103509463866605616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539297) (lf 972878685588357156) (lf 3539297) (lf 3539297))) (node (node (lf 57727649128487) (lf 7822284272944942678060) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 8559955859918876213260) (lf 2056403) (lf 2056403)) (node (lf 954857684640038923) (lf 8781623053369664536624) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 7527046286980976582794) (lf 7084324429206577840156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995960976) (lf 116556688949300) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825607806998102042) (lf 666609718516678668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 7674611227969055965204) (lf 3383707) (lf 3383707))) (node (node (lf 10604437650) (lf 1116978477548617756) (lf 10604437650) (lf 10604437650)) (node (lf 1153027620231119024) (lf 126450951569466) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 16443179040) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8560145018799807512602) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 112158642372648) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 51132727140427) (lf 13422805064) (lf 51132727140427) (lf 51132727140427)) (node (lf 109412288176133265261609034) (lf 134704670638148) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539307) (lf 8781587017975575740452) (lf 3539307) (lf 3539307))) (node (node (lf 94569476931722) (lf 8265096202707324796972) (lf 94569476931722) (lf 94569476931722)) (node (lf 46734814781461) (lf 119855223881814) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 828752500785184780) (lf 8523800679) (lf 8523800679)) (node (lf 109955995090955) (lf 972888582535184458) (lf 109955995090955) (lf 109955995090955)))))))
set_option maxRecDepth 524288 in
private def p29432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c38c46bf8d7e1d5438e50ff8082010c69950fd831207323eac0590c661f5287ac1eb160143c61848423066d423e31984c69a03282c12c801f040133561d68d54824f016c0934cc9945628bc2ce8a3699630a7412e86430c7e0c0417182a9011a33246808101008a00d46584a2d806e423a33ac0ad074619d236cc7a50db1285e01a80448d2b1e4c34a4943969e2d242ce8b468dbf1a543c9868c8ceb022434882710cea1b7a4a0c05300aa3372498c1b1138d1aa63c186a88cdb091c02a8633075215ec50b81f30d9219b434580890152335c2398d128d47250c4a4859d128107be0f78a2d220d07be0f78093126107be0f78d6b1a2e190c32086a3046a24c40b18cd5020243c2498c1ef1ad6094c49850f1997e00f4852493192620b8a84ac7a50d491a8e64f81ef1ad6345c05190fd04a601441018633043a0804694801f004600ac35e8cf3025a019434086690d464254171809b02ce058c1bc8db919aa36740608473022942560f789311ad7190c3208a07846608dc02e8259140d28b60f786430c82022c046808f05c609dc0578233142708dc503c19504011c563d18714910b1e9434541ef83de35aa34bc08921ea1aca091c63300b6048a13cd0f1025a016464f41ef8d2e07bc6b082f105c6023413c41ef838a35440f782051a52081c64f803b0edb02bc02246bd82be282a34bc08f038a35440f782531ac208146948207193e00ec02246738d2e1e0c35e41ef8ce635ac1788d6103de1db40de8d2903b60a7469f46738ce6284c1714673940e19cc4424a1383de1db412e82531a7e35840ed81bd1a51281e319816702c636e466a8d930846281a49dc7b70f1522160b381631b7233544428d9292630bc46b548858846284a0e2c05d03891f561c783748fa7017c84a47d18cea1afa339c6430c7e18cc04680930136059c0af8db919e6345c25884a908e643c46ce8375110a28240a0838f09c907be3198949127607bc0b38a2d1b7107be4a189310faa07146a881ed03de1db4512858909da1f443e986331276252487f82d10ce60b8c047825d04a634fc6b081cb0d7619c434691050112029464f910780660112882c62921da0d8432e857f22071ee43bcc7ab0ef119ce6b582e5128624c43ea81c51aa207b43e887d30c6624ec87f82f11a2e358487980a91b4e43e41cd90ed06c219cc6dc8d9d09860f4c1ba51018d7e022433a8690824f18cc09341c584b207f20dec1bd002a071287fcd1721fb051c3198149029633cc66a805b024d43ee0c481ca824f032c09350f984da43de04486d721eb1e8c34450f3815a09b436b86690d1202241cf8d928ce718cc054826d0dae1b7433486730d121ad404490ed1b72130c264817f025243c40918cf2a1e304a4095812d197e327c877c03900f143b61d58d92945b12c449c476d8c8217742e68515145a1db430e8d6aa1d70974872c19303b128b651690e5146943a632085dd0b9a00dc28d50e585a218a43b684310a8a28dc6d8c5f90cb23616831860c8edb1db487289eb1b6236146c950e7802e008c0dd4d85867a3612872ca2d0aca28d233fc7b50cfe31f63d3863c945b19042ee85cd0a291db6872876c941718cc4f6c05b024d1db68738db10bba17541688cd50eda36fc29d89ed083a364a4f6ca0b0a9e24e23b6ccd51b6231f4314854520ca28cc87489ed0ac228b427885fb0c1e1e5433f876d0a52107450950e99b62110450950658bf24192873c29d1ad5439614f8d6aa17b026c17144118bee10420cfd0bd0ddd06760ce819f0bd1438e2f9845f0ac6187a308c4090e72184433ec67d0f3d43862fb8650a1bf126c0b884d4a1bb01b41cc50db821e04d286cc5f9218142de85b86eea1af1e5c372c7ab0dc919ee3cc867b0e0a0ba286ac6690e560f1a869c603065a109a868c16705c6433e04e84c4a19b181c2f98661056e188a865c75b0cfa1c1c17550c9832e0092863c67f0e0143160be82eaa1871ccc3d58756a18318ac32d46e78dce0bac33d8704a17f1ed485ec7b70dc542ee14881998c7a066437350b98bd618423c7c78f0b911cd63cd87348d3f19f434f47438f6e1d0a85bc7b70f291cf63db873ca16b1ab4859c79b0dcd42c600f802109f907e612c81f8a15f095c0fd50ad8b2a0e42855c4d307bb1e643cd875887af0f5c04883dca15317d420850a78bde10d41f08406a14b02d402250a386b2012a313c65f0c4d1ade13786b70f461b5a850c08d012212fa84fc2c90ca1427638d909b8f061a5a84cc0970049425e31e876503331e6c3d64197832e06642f45095876e0de2849c355008d42463028624a11f0d5c024508d88c2189a845c3b307b5422605a8048a10f0f1438a90858f461caa260c2550b6112f6260809b0979420e31e82e90f521eac38150819bce041471e507f859a194283ec2cb0ca141ee249862f06be162c83cc47720ef18f43a190758f6e1e9a839c25b03f941c62f5860f0a1241be3cb87638f561d8a836c63d0da61e243d7506b8bbe17442cc8650a0d30f341ea809ea0cf17ac2fc862b0a7e150c2a2859b20cb183c32c90638f2a41863db87b4a0bf17ac2fe84450c21416e82d905d97be10dc603505b887a11245e74b2f87de0fc40124b2b8b1a26ca589c48f0c5e129c1f3847696232c4421e844116252c46588845316552c665978b3d08762c62306c5eb0c19) (ReplayFast.packedGroup 6 0x804011863307720de28c2c3b52307096c2d751819a2e35f413c82bd0406046400481f08d271a4c0444ccd99a211cc6664caf99f604ac657517f811a026413e4cc5998a33ca1b4c57b06d145f6319865508e624328bdc4cf210945968b28d1286c7091415e800b001a04641b181f6a2f3022434787830df60b72886d10d1b260e946ce51779af2059466551758d1202224e6c2e7057a27328b9d15b047e350a8b8c3ab19cd45be8b7824b049a34ba8b7cd3f049235f28b6c6331a86352432a84731869440688081cca2d7059415a5169875a34128b3c57b1a8545960b38d02a2c71eac3c685c8956b12c455a5161857a0b728afc09b22bb02642d74afb8132024c0c0818915f520ee28f85b28fab18fc02a805100ae33ec6478d491a8e1f5421184e51a96133c41d515b848a08ec6a9515985ce09ca8abc4cf079143b61d790eca2ab0e9c044515384a60ab2442c00f0112221433546cd8eaa1b328a8c0ff02c60ab28a0c1952281453e26783a1210945360b280fe8e231e4c388514b832a08ca38fc6ff0e3d087e02c821f03f9452612a85aea22b44540445147832a06ea8a2c68b0111421604483c9210a1a228a1cd41057a354a53cc05d14f1450602e821d03fd44fe30582b8a27b0af40f8513b84a60b8a0b4c09902d144e602a81f0a26f43d40444d9b8bd6366a89ac26905d933b61348b4899c30b4c1744cad849e0802652c7b911431eac3784169811a09fa027ccd719c2337c4508ca50c8618fc01a80450eda023c0a08cad124a05bc0b48b490602013c17e4ce191423294660c03521492a6e30e82b894831cc437f86869233094413f48a19232336445080d7148200dc3b68045192e023c04688bf125222cc17182d319c529363cc87049233246406b85cd0bbe290420a91349483190c0a1910f0ed9246645089b314822aa45268ce105a60ae4671829d053e336c66081dd020633c430e8cec914326cc67082b712322a9c4508cd9153633c489b80b519ae0134083835919d944de321863f226d246667080d71366190c31f80df114233640d88919226f337c0ed8cdb1a9f0a7417e49198c8602d409f804521d22462450cce101ae353c4504a798336095c10048a18c8618fc45090a505f9228606b86430b9a177c01d8415028644d453c80e1114144d606f80e311d944ce26484bca263183c896c63d0f2e1eac3d451298dd21b1e3c486c6a24b004c019814502491a5e34b817ea1eb1e0c34750ef811a285a863c2551a3918462f583e308a21244308467d8cfa1ce2851c3dd09a936d60ed8d1a9b3717e43074d918f721d163d58744953717342ee86410a8a155428b8a9a9a9f329466b8101053e33023ccc79b0f311a4634880888e831d043ae87bc8e671eac3994b078be20a141484afb8402350a57ac63316122bb45838af515f62bfc25485471b691bbe86386ee8cb71804255865a9a7b0a141474d319ae60ea46be412782ba049a68ec3b50b5d33263db87b521b1331666e857b19d1322e01b8c8a99630ed404f4cad806a322a654c08d012643ba64bcc97195232140958c86995304cc0968ca4992f32a466b8131191119b62f8866c9917011404885ae8d47026c2d7466d850a44b2334c1f301122214364404f83de013c0208241196217742ea8cad015234f4664805701121a2433486810a8619b40138033006e35ac0e286710d46076c6458d1d070e01a2338ccc5224a323a336ccb10baa177465681ef009e34f466480410152090402b80890a861a3433886bb0c8218cc2e68045011a023c04880af05c635ac15b81c51a62077c6a785670a36131c0dd801f03021af40e885271a8e325c103866c9a9f364487a8d4e999332b414f804f196207bc32086330bba17542a191291992366c02f837906ea005c3b683989b37333489189af03b6077c0828d1f1b36365c680c0372145332632086330122025c0228017006600dc6b5839906ee34046645129996217542ee854303de18cc05b80450022005c01980371ad6332468083b106f134f6319839b075e0eb46c68d3982ce131a656c04f195a07ba699c1890a4e0742698c04121f6073c2938d469a331e4c35d4d01a252347a662c20b040e3462656c041048232b4022808d011e02bc05b82e31ad6322468582e5038a014433a820719f532b63218013006600dc01a86bd1ad632240a08cf71952335c098820b03b62182027c29f1962013c6988cc5195a052c67c404f809e014c02a8cdb1a56057c6804d31814244ca656ccb1198a00fc0f791350482022434686710e3233e401f9135020204146568d39006a012c02283591a6634c404680911a7a0c148988521066d44d61d68d328dbf00fc04486df01f544ce0529107191944c63198423098e34ea897c0ad011144b6147819f058544ae3db86ee9b23148c2938d90a1eb43d46645129840608140e28d48a24f148463046d98be20a3c86b860e8d071a0c36c826ea24b081464551239a6a149c6c351218f4a1a0a87bd0f704dd41d62e4863d20ea1e2a88fc67f0cb524ee28485c912761d8288ec0890d1a19c435d81cea2371e943645119808243f287ad0f518c1445e0a4812d0112019c88ac6890f461a02889c059006601e2888c047221f190c019803502851f561d887d4a21b0ea41d68d868cf31c7c04486790d25442e3468088a2130224198868d220b)) (q (ReplayFast.packedGroup 6 0x2c72000c001012602640a3842119c633a466d8057008209248af800b19e6450410f81fd0752336464382030056248c08880a319ad248e1c38ce4923f35d46b986430c8232541ca8141070604b446d43bd88e646e41de45779936344c6d1812d070622aa210c0530002051c04d90ff229244348b784211ae634bc6be8d7115f60c2429385771996030448f857b1a86469c8a08d1b0056003c33587a50d161c5c04490f10146459248fc5d51a5e026c8a48d7d1ae2149c2ee85430c8630c457f810f123e43bc09f45779a5e026c8a48d7d1ae2149c2ea85dd0a86190c31980f522ee340c2398c310af6350c8d3821f025a050448344218baa00042f08421056a026c8a48d9d224617542ee85430c8618cc0b28d990caa2c0c61a82bd021e3524491821f028110862ea85e1056a000404d91490132024c0b28add0aee10846a640018002017412785778aee0802575c0b90df70ecc04f4577816a056e00a80448223445403440018bba1754000815b0016054c6b98d2f1a8635f42bd85431ae230c4293811115fd056e2bb8ce32342056a2bbd1a1236511c615d847508e2194c2bb857120e900062f085d5056a32bc37d800b00022baa638cd791a0618cc31f84e51aea133c61343bd9b7218fc1de4aeb8baa17742a180b515d635cc6978d711afa46b4293857b15fe043c48f910f00892bae31982bd15d636745818655237d2bae31984c715bb0af456e857b161219548ca4add8baa17742a180b50c7e364c6dc8473218e2b741dec4e518e2369a005ccc5009d000665786fb0736024466889410c6617742ea8629077a12941d990ff0a8600046b98c791a6a361c8b08d9d057a149c0448aeb0d161a343d2879300161c64198827986720132000c5d50df617744a08caf077a150c87f83b30736024466880011a5e35c46a28d7d0612149c044857b0d1a30c457f8793021e1c6448f833106724442000d0ff0736024431982bd03ea0004576857b1a2e02ac044868b0f4a1a94364918083eb07d46c44001857a17542ee854321fe0e6c000857b031e2bfc3d2868b011202ac67c85271a0900061cd80911a7e345c0c480ab01121a2c3d286a50d9207c40fb820306be09e40898001017a445c65f8c9f00721db2638c633057a46e457384cf1a2d0ef604885dd0baa150c1de83bf15ba31c46b98d991b3a0af432a8b0298e331c46bc8db9057a15ec8ca4c718baa17742a1847318e2431c618857b1af9431e31982bd23722bac69f85251b7d2b761ab856921d2012237dd0c719a22b746758cd701561bec8a44adda292431c6578cd107761bec6a2916115ba344c05591b4a2c336540558d0695bb0af431f84e508e62b726a2cd750156340a210cd510bba17546a38543084245b2657cd4922c235441d48d2b008202d466e8cd1128233ec6578d450112028c8838c8e9a8b18cc263868f0f061d4c67d8d51075234ac6a18d4d0caa11cc25c84cf235e351a657ccfb1a9235441d48d2b008233442ee85d5195e02240558d4b1a8e0ecc2108d4d0a8645b2657cd51075234ac020868d0f261c646578d4d1a8e0ecc18484211a960cc419d8d44995f1a2c3d286a5195e350a8b0c0b504aa458404f801901fd45866a490c71a960e74695804119a225041dd91610112029c64791c380661db28b0cd491a8e0c2466e8d4d08e60e744a0868b0f4a1c8c1b2837d1a8933466688245048634ba668ccd11a851bee87f83bb07362504044868d0d1e1e4c3c186bb0df6470c8b0809104aa09fa8b0c2e521fe471c8b091c519b5471e87f8d2f238b09540c4918da31a07428e1c68b0f4a1a946a18d4919ba3534657c473195d47061d28d70a37f131c6cc51739aae35042bd8d60a2b7456c8b98d40a37b015436f50d58112435434444219aa2149c695441f8842107c83a4cd1849234aa0adc15702b633440938cee986334bc6be86330bba17542a18d710a4e30c28d7c6330bba17542938543186a19548d74cd599aa35828ddc39b230546de3198c3d186e16746194c7198e2351c8db8d711b1a46e631982bd0caa2bca8dbcd93076a36228dac3bb076a368a8d8c4a5236245ea1b4c30906d12b763198af315ce12ac56e51b382a605546bc51b1877e18fc26784e50c662b9c6168c2703da0b646a15167899e30a287dc24321f5212e319805d22ce212a8d6cd7d1a5e18cc2ee85d50a8646b28d7cda31a9a02e48d451ad8a4e30ca8c0d181022d46ae3d28722a3530174127809e86eb017c1ba51a7992a087c6a14caf81fe054c04e809700a6007c05d80c30402046408a82bd195d46960588366a32718cc1bcc05f06f131ce4d789b30b3a26e2638c3b31b110d9e128809e83eb36546d3857b03e90c2e2bd8b04831f1a943648723031d07d62ee85d5232634da005c6c90d4a014c005800d0616044c0fb84950ae641e20c8c091013a09f20c7c2bd048a054c029862908ea11c41b1857b06ce07dc40781f516120dec2c98009030a06440c782030ca6044c094806320ea31c4639803b0101468e12f85aea3430eec8a4519f87660eec6d3519d813a131a8cdc3b3098d466611f82491a59465e1dd84c6a32b34ec6dc85dd0baa36348c9c5430a4e2bfa10fc24f043d46462bb90749afb07bc6be518f812209fa581cd9d0bba17542a191231605463628f85aaa317081c4e65189877216ba8c3c05d04b6) (ReplayFast.packedGroup 6 0x190c31f82fd19ae0b9c027812f0ca633ca08bc05d20e5013e000811319c618fc32182fd19b6466466f8cd7015233a402b814d008233bc8b880890d121e8c36b82e7009e456405b81db03be33645168cf0809f33bc66b8ce9009e18cc31f864119d613942678b3306be2c748e183948227044c0008d7300a6340c0a481171a62098c6a98d03015234bc020823d1afa18fc32182fd08ea017426181fd0402080c0ca8db521ed130e04c809d211d11d60548041047a022434587a50d92350c0c4857b03e633b44d942639afa35cc6bc84731096098c23a84c31afa17742ea853b236d130e05b86430c820d5c5168049002a00cc11b81fe88eb35cc6bc84731afa340c0a480531aa602a46978041047a34c4044868b0f4a1c8c6a183691ae1098e6bc8d030c6618fc6ba84e522cd045e697812f022d07de12d85b2831f00dc024412f8776457484741179a0605240298d79074e11cc08b91851aa602a4020823d01121a343c986bb1a8602dc1da8d53047a010432186330c8216a45778c370a3e07ac87e8a19045e077c5168d7a822f340c0a480531aa602a4020823d1af20e9c044868f0f061d4c34487a30e9e11cc2cd863f18ee18cc3148d7509ca31c42678ae7185a12dc30086590f6a1ee43db87ab0f4e1bc43c6811705820a1454541178aea15f415f863d0b9204bc1bf83e10945044e08980012332190c2f085d50c7e0bf408b818f1a6a355c683804105ce02a423a916b1b31063e08b85e10baa45ac31f864300020bf40898add04c634b467e8cd51ac23574020818e83e318cc55b8ab908e615ec6dc41178c7e190c00082fd022646640a980530c66045c69a8d571b3a341c02082e7015207dc23a8d9903e2131c1cd857683e3355c68380a900a6190c3198c99028207c4096809d118622fc261859f09921a5a23acd071b3a054c02986430c6643b432a8089166e2afc344810f0f46230c359910f028205fc05784cf099a36548498d9683ef355c68382e70c7e190c17e8d4903eb0af455d41178c7e190c00082fd022646640a980530c66045c0fb826303ea11d467c8d17098e01048b4805d013a0ecc0fe8d0b0406088c0568cf703b643da23ad19905ce11d469f86538bba17542a1894288eb02a4173815300a618cc23a83a9098e15de020805d013a0ecc0fe8203044619d487c81db1a4111d6173815300a618cc23a84c6808f1324057803302fe04a403d83cf008d11d6020805d013a467c0fe8203044643cc0ed8d2884c7000408991c304c50aee32a8b3684c718fc32182fd028207c4047847505ce0aec13180411036195469d44758c86050468b8d1322fa285c64b42bb8c6618a417382630752063c63d8c9b025a22ec45488c308e222fa131c6331b72327c239812d117507de31f864305fa46640a980530c6634b467e8cd51ac201040c78d5d03ea00cc05784c700820ecc6ac8d5515f60c24293868d0f261c640248339066107d6319919d03e301743218641142607f20c7d19902a6014c31984730caa2cdc0be81790972022487a8752822f18fc321800105fa044c8cc815300a617742ea82630aee2b740f88059015e027c1cd83b321fe150c15d82bd03ea045c34587a50d4a1b240fb8009031204640c78d3e83ef07dc2bd8d1705ce2aea15dcd5119f60b9c4a141f18002044c31f864305fa15dc320823302820aec55a8add0c66466c00081130c7e190c17e857702820aec15e86410466275456e8633098e062402082bd2332054c029839b03e21e943458afb03e907c615e80530d92063c0f88207193d0aee32186410466466431986291aa231d46958cfb191e0104173812d06c222ec43f88a9118622fc24784750b1a0aec32991908aef466431991731a5a35048a18cd51ac22034576818f0f4a1ae46998d548227044c12d805d040206540fe8203000246640a980530aee34d46ab8d1f1a0e01040ed82e7015246ec87c45778002044c12d86a30c82190c02e825b03fa08040ca8237030215dc1dd80af013d15de31f864305fa18cc61880af013e0ed427290ff186a34dc67c85771a7530d6029815323322bfc34687930d764632618c6330c7e33f46ae80af08e6027c1da84e51ab2133c5998ae705a630b2089d15f02252ad667c918b1919044e00081131a920af46ab86430c6618fc17e8d0705ce465c3198ab7157e2ad46cc411382260ed431984c715b90d860a980530c6635046478cfb025a0294173817f117e22ec35a8361226d2c0e347808895bb18fc321800105fa470c210c6430c8208cc0a08421057a2b744ea84731a26462c64d49d58c662adc4ea82e7040e322256ec63319fa32446ae812d08e622ba210c6331a82323c67d8d4d025a0b9c23988ba8227044c69582bd000234b432186330c7e0bf467c82e7156e11cc8cb8d3a822f0e7489741138002466432186330c7e0bf42109197015e01040a9805312460af40c48aff0d161e9435286c903e2080c8898add0252045c08980c119992bfe57d8d591a16368c054915495f70e7404480ad015633f256ec0af0c86444c09f80c301fd248e31f84e50c66350467d8d4d1a9615de1738473099e2cca210c63f0c86000417e86330c820e540a091970c86190411986330c7e139421082bd0aee11cc4578ac715ce2adc4ea806302ee3222210c63f09ca35046478cfb1a9a352c1c182e7099e))) (q (q (ReplayFast.packedGroup 6 0x1d1c23b47a58e62007c07547a385e619423cdc01300891e4e24786668f2313441e2478f860a0cba3c6c1cd001a0cc23c5c3bb0ef91e2614282c08f0f18840cf82c08f0b0e2c0334783847a148c35b81cc8f03108c07d477d84c216c23bbc03700891dd62928231860a0cc2116c2310c9e08b20e1c01f03851dce0aa87088ee319c437884d28edb030c87780fe8d071a0c03242b38c3a15b2155c2ab0bb60aca35fc6bf0661044602881108ecf01048804765808244723aec62b223d1d6e05191168eab015489e47538742455a3a8c4a50fa91d3e11f915886d3015c1b4474b808634ca1d3c3a721e11cfe31590648e732c4458c466d8c6219b2398c03d03751ca63158db08e4717cc84645858c5a16122c1c62d0b05160631685808aff18b42bf447f8c5e11fa23dc62f08f511de31784768a1717b4285450d8bda14320e5c041039501a6028806883e701540f9411580a6045208cc05302310cce02183328663010c198406580a20192197c043065d0cde0218336866b010c19a41d1808207420e6c0410399073e02081ce81f700fc07d436580ae0d92033c05100cd0a4e2f88292852317c414842958be20a52205c5ef0815103e2f7840e881b17bc20644098bde1022147c5f1051d183e2f5860e8caf18ac32b42c18c620b0223ec62f08f911e63178478858f18c416342c58c620b12161c6310585184e2f58612880f17bc20346598c56196232ec62b0cb9143e2f6850e8a0f17b428345098bda142238cc79b0f1d1c4e3cd87708e1f1e6c39f469d8f361a72385c79b0ec919be3d5866e8d9f1eac36746538f26194a384c7a322e918963d186248dff1e8c3c046fd8e161c2237cc70b0df11bb638586ec8dab1c2c36a46b18e161ac2350c70b0d411bc63ae875a8da71d743a546c98eba1ce2357c75d0d5d1aee3c4877c8d6b1e243b946b38f121d9a32dc7b70cb51a963db877689471bfc25146a38dfe1e1a34bc6ff0e611a3e37f87128d1b1d543c2468b8eaa1dd2344c7830ea519de3c186b48c4f1e9431346758f4a1c3a31ec7b30c7919c63d8863c8cdf1ea431e466b8f5e18f2333c7ad0c7917263c885c88cb71e2c2e444a38ea2128a007c677001d194e337800e8c4f19ac00746258cce003a16ec2bd02a6091416e4623808243ea310c5f11a79187e315865a8b9b1814871457d80ba42ba0fcc05d03f115de2f986268aeb17cc848437180be0dc2040c059010101f602c807c8a2f17d428b437380be0dca1bbc05f06ed080602e820083f701740fd41fd80ba07f20ffc05d03fd14762f9861e891318cc244448b8c66122a246c6330919121e319848680f7016403d407980b201e203fc05900fd14562fa85148a3717d428e45198bea1462261c5f50a35105e2fb8416882717dc20944158bee105223ac5f30c4110862f98624883f17cc311412180b6048208fc05b023d049602d8124877b0174656437f806e42221b1c0b714590d862ca8650861713d418842ff8dd20bde3c486d2857708fc05482e704d907d63aa86fc83e30bfc32482f682271bfc394404780a20294105802b00c9000600081f10226190c022876d011a011a0f8c0c521de282a097c235016209fa091c05b02c22baa089c03500b6190c3199124808f0514091400b836241c2000c00114f2011c005811319c6335c66f82e70c7e190c17e825f1916337c12f8a7919ba190c3208cd9045e081449985ab03c214cc678408984a209f2023c00114f2250432186410226011c6b98d531a8602246be857b025e02dc0f88049006a00dc019910f045e19c464b888c83e335f42ee85d506ae35ec29c91271ae104be0238d73000229e46a18941022602246be857b1a06470c48f408984be34748e08d030292354c0548a7922b635c402180890d1e1e0c3a9868b0f4a1c8c1848d4318ee18fc31986291aea468c1dd84e51af211cc2678c7106ca2b9c25b85750afa0dfc15f841e808f18fc321811305fa000453c80471aae341c6a482e703e9011e00081130c7e190c17e812f077a011c15e83630576016415e8363016e29e432185cd0c6617742ea864100920d5c1aa85390a2a07c4185822f00fa0f3c25e430b832607020f8c5d50c7e173430f82bd03e2138c57a91730af60b9c68b42bb8c8629e43208233057a02dc2e685dd00920d5c28a82bb0616190c32082331ac2345c33889cc8577064c0df40478c7e190c17e8a7922b6354453c8d4119f60b9c15d8d4d01520ea40a989410c66351c02180890d121e8c359836100b2011c25e43619a8233ec02182e7057635343218633028244cc1b042bb8c6611cc15d43bd8002044c31f864305fa29e40978421057a0d8c1de80450c6611c60468091098d108631986291a82354463a8cfb05ce2d3c5a48b3508e22aea1dec923077a0af46ae8d1305ce07c2097c00104be347409743638c66190401a8033221e325c1cb88af11660d7c455412f8002097c089863f0c860bf40a98a7922b625048d180970122026c1dd8421124604bc618803315fe1a2c34687a50f261a94364871906c616ac53c812f02a6147c23a8339009111d623a83311b1a36246828473015a46c223ac3a5073a3622131c0b5220d044e0898000825f18fc27280431a8e36346c48d05057a133c40541138c86013c05a825114f2190413e91070469013e01b90a48003044c0008ce319be) (ReplayFast.packedGroup 6 0x2dde05a827e92cf0c7c18e896696e72ddc6858b728907034c24150db87da12226c2c16101e5044605383a30221222e24a90da90eb13ec01248638bf2361432b4307860e0df41b2457d833615f2430c0310692140c19245ab8b56218443e81b1111521860d681af113d16ae43088750366218a2d4c5a9013a16aa8dac5d70b9e17742f1819d236709440ec5085847e02b48424b19868e0e2c01680a7073e0c1458c910f0e2e441433a872f0646112c1e24b19868e0e2c01680a7087210fc1918b19078946c621c843f088a2f828d7c305073e0e2c01687b302221a1407c9105065d46b605a9114a34f163c28351078a4e441a032c13300c9468e24883e3080d46862448378a33f195c83190b8a227060c889519d89b21eb28cdc485024146662fb85f308c501961058064a32f04cc0518066a32b14548c8c5e3082901a61058068a31b13cc28a47a385ea1e8a8c5c183039546163768294a30317f485c517d8c1e435c148517983121d9a88cc243223145de6648d9aa227076c8894d73892235ca6d1cda3160d06362dd8290831706340c5865aa2eb13b42c48508a2e713cc28b51718ade15b427984c28eb7014c3ad516fa3561ae22a0c6e5052914f62a085d70a7945b60a58dc0a2d717e432b51698b3201dc1cc516785a643628b2c5d90bce0ad28b0c30906c945763cb915b8dca0a3a8acc1b10c4136c66d88612a2af1b9c58351558e661d5c8a4c49709a937de2c88df6a287181c15b8eeaa283165c328513d87c2101a89bcd97051d44ce2f18410a25f074433980faa01f3fdc293900ea24f0ba4892c6fd0f7d338e1668ce2a2471b94148511f9aae2c1a88ec5970a35445e0718cd49a9719346a5511586b20132889c23d0ecd44460ae80fea21f0c1419e832ea21b060c883c24b0399440620880eea1e300cc87850ff8122023c2d94483890627b287ec473023143ee0a880c101f543e618785e8a1eb090c0e850f3827603ca878c0af00911a8e35185a4a1db05040a280c513d943a635d8748a1c71a9437150c7a18e037c07188e8a18f227c0708a74a11f163c847509f8cc6427a64fc03500951cde22f84108a1b0c7439b840b0b86171c2868d9705211cde39b873b0d661bb464f50af8b8a0a4a84ec31d212713b428350918b7216ec6ae508f8636154c283508d8c9e422632382fc83df07bc13085aaa0e717e43064e5589e6395226ec647073213742085065859a166403b8232833317c40cc4eeb8cc211d272bc49f01c235c272ac5610a29384e1058e129bef06bc2874cf999f213526f8c3cf09cd37a624e89429b73099410b4db59cb639540968dce9b631e5c3728b069b4f0a446d1c6ed0f4242e26cec45b082136662848d978d661ba26cac2cb1aa9364e85986209b2308241028e26833306643104d8d8f2e362637286209b0f38041038f469afb13b42844d7b83d616026bcc35f08ed35d62258d7387c610226a9c05f00b6354a6b8c3e1087210226b0c4990ccd35762048d598522355e376873a9aab016402d81409aa70fb42464d518022006c0dd452d8a5a17a26a5c80d0469351e35d86f49a8b19ac35985069a8708cc04a808b04fd3506008801b038134fe55b85809a6318c43374d218c623482697cd311a5e39740988df69a6334c47754d338dda34ca69ec285217534ee33e84088e331c643dd4d37812a022c13e4b37966e199a69acc91080d34ce3d0860e9a63395c0998df09a5f04ac0968dd09a5b095c0cd81d89a5709448724d29930e25bc18d8968842317c4372866f04220a52690c58d03d631f468fd12b058106860d081a30bd1347602081830c49346e29383349a2f17fc32c42bf8c620afc8b14d138aa62de2685c54d0a8e2dd2664ccc90f29341e837860e9a0b13b4286438387060df46e94d039b2211e267ec5271bd133ee01e80ee99f31bc43384cf78e060baa678c4f919df18242f44ced84ee0b242cc806f046533ae26185950b2e0202140c3ad0a420cc2115c22b016201f213dc281011e09ea672d0b30e09338e03b814499bf2aac4a885551539336616882fa99af13ac2844cd587c210cc204493b89d624ea668c4ab0c3e1354666c6f10f79332e33086508c2317e430840f3818a047a076c0f3002603b2662cc75082132fe1f68410995f11746454cad877616c2385c70b0ef5327e14985c50a19325e059807c99231b243384c8d8952123c26a4c8b87da104a644c5891399321e39987630a0e170c203447f896211fa63dc3ed082931e616982c498ef19ac35d858298eb178c28a4c718de642cc5834c35894a1222618c4371862102223dc4a908f530c6364879f21712cde39a8408966717e485c4b1d84b20b8a58cc6750e592c462fa836095ff05f426b4afb81d2105257ac4f709ea009256ec3ed090d248e2488922957310dc4a14ab78d7619aa55ac63d0b6a42e2516cc7d050a44ac1634a13a25a18324eac285058d273602b80551281250e89690b8928313b42c1492387c611f248fc0410e3a44143e8910b000a073245dc013037521fe1cc8374909700f40e0481ba2421c5a1d3c03f08460e9c84e80fa901b17d40e0480b847e0b9c8bc45ad84aa0ed42d647d58b320e5a3dbc091011e16ba3dac5210b491ece053802d071601a23d8c03706b201223d7c35500991eb623784be8f570ecc26247a987660d541ed47a78e32)) (q (ReplayFast.packedGroup 6 0x4892893d1270cb14b360d6828ea5970f7c20852c9896245aa963c5951ca9218e255843d10c548969128414a58b065c0dd52c3a2b61ee223ec10d08f94b062ca918c987318ac3178c38a57f035c09f52bd8cde4a8638182ec827305dc9508138a2ab10cc8aa52bb89e6151428c52b98b2a130a95bc4ab21bd4ad61058294a5672ee42c98a2ea563126c24c88daa55f05c467c52ad98b21644517502fa05e16d42e08da6a557366c954d0710f2e17148ad52a78b7644da952c0d7086247e430952a38932123c5ce413582e204d2950c5f10d5a1ac4859863d0b820a4294fcd9719ad344624d8d10a53b06cc0d8893ca537182427d85e8a53306cc0d88946a52f12c42548c08a5274a4c615849512294a4e247849b12152a2e531849315150d362f185d9069947768ee889d092a2a2a8eec48f0936226a817c5eb23b92eb65d6848f09322e82616c5eb12852eb65d6849318592ffe2fc85fd17fd21c62478870942717ec2fe8c16869b07542a1434b8bd6284a1a2c34d06960d148175251a5260a4a8eed2510cce16ec8ee5295835a267a949c0d7082936666cc8294952b2a5424d88a4a5231284439528fa51e2eb42508916a51f126424d88e0a51b4a3453184a111394a3624c849b11294a2e1f69289807a1052881c59d24b6440c68b52878be219ba33dc67b0c1d341e2c48d0721254a1692d910324f54a0e2c8866e926706cc0d88932a503425c849527f81c6102293ec0e3247d49e63769278a4f716742ff8656990f0c7c64352798b760a3a93bc491092e2a2a93ac437181549ce071920ca4e3172c2e78538a4df06b44c3526d8d161c72935c1b1129149a62558656a4cf0cb42a6844121721e74932c6b50a5147be278859d23dd498e6cb8294a4c318ac2fc92508e0b1bf489a469d8e0a1a740854d358bde34d292fc5ef24be19c2903d2070525497e36491ca9a0b154c68250f9861a43e28c2d1850c7949760d9829493eb16244fa525b89e216742bf52598b1a162c4df4baf8dda0a4a511ca230b22163c4fb4a239446164c5d749f58b1a162c4fa4b83a4b22e0c468849911cd2e0e24d84a11705496624e8497093e235a58dcb1b094222e2906d0912419495e2fc85fd12012cc62fe8b3089fb0c3c27e50d7a1ae183292ac1b119ad494e37586ed0d9218f42df840ca22f445c20652518be2250a8aac4ab22aa3352607cc0f1889493e2558cf8a49b409480f833b202d492e2c4866ea49318b42768589248f425c2845245876210441f783ed06f1490e3028542a48302441bc523fa3f242e291ecb2f082148ee86b8612a4731804258875ca46f3334269523586f20ec41cc523382e222f2918c2c9199548be2f585ed153d48b68b8851a9b2317f46c8522b803e0084100809d06f1485604c809b242948a60af82e293ab04344ea52278042005c077522581ae0a42911c3d1013d48862f9865f0ca125062c48940981f10cc607521f81ae04340a1521d861e0de20cfc19f0f11486e3188d3d8be234f285bc2d31b3642dc3c452198d921da290bcb0721ae366a0d1c1a3032a145a90ac20100460de28f0d1e10f75484e2268b6ea17f42fc32c5211886e2a12907c1a70985483685c920b8f2e482637287332259481e2e38408a2bb069c8ae8612a3b718ac8ed418d8cde199c3cb90b3031a183a902c177027146362af918c9923324420652038ef642cc14a52018b3a2de28ffc59d188d47f62ce8beaa3f7167455151f98a821e5a394c59d0e51002e2aa800aa3cb0f848f251f7802e07028fac5cb0ca130c61f08c30999717cc66543dd87ba184a8f9c9d5033e18828f8ccc9217147be19685288b0b13c42ce8584a3db0b4c57051eb895613528f4c5fd1511479e18e90a6a3cb0394618c5fd1861478e0dc84c2a3c31e646cd51df925603945f851dda1660a428edc66f0f2e366a8ecc2d30cd9475e315866f0f2e41ca8eac7970c19474e6ab829498ef17b463b4d1182ee04d2223c447089210cc5b44d0d9a1a132c2688d10a32f0b4417e4c778c5a162463b512d8812445e2e38290945b18c451651118f321ab263bc4ed18ed43f631585f91285427689686129a1b34342678da8955318ac3168aa89b2310f44a14d87953a16245524065815201926a5c64b1a9535d66c88d8684e702b413943a782b20e9a3dac3ad0f691e0e0ef878280d300ac0344d1b892e445a689c4911ae905560aa90fc9a0b162484e4cf3875a346a674c5471a251e16053878488ff0f9c23f447b891e11ea3aac2450ea91d4e05587528e9f02a43a74369874a0da23a5c2470e951cfe2f5873e860f0e741834ce78052465a66ec5891a09336e0659110811302d40444cd5892e3352391c65f0e452736029805719d2339c02a8cdd14f2336c8c38cf30bba17544e6448382c2120a8dac52f2369209624784991049474663d8374956f014c02a89d485ef216417b87f6939b149c2a1885685ef17c44e6862d0b0e1f9c335805100aa0bdc10c81ad0fb5273631685870b2e214c55b89cca39f099417e51cd882a208606b8294903f118422e8821063e207a8e5c0e31ae1472622e841ea38f116c65f51c583c6335c3b186c4a383007c00981c0a37f179429f51bb8bce0ac28dcc305066501fe059807ea1eb062487a51b7a36e31642c78bb8a36f162c2c48bb098cf180c2fe860118cd342e30484f30a71) (ReplayFast.packedGroup 6 0x1229dec45b09c54eee0728b06a14f127485353b9911642d685a8b06a76f0a146d3c0df1b4d488e911937aa76b05dc24d84d4a0e731a42c58bbe9993332483953b3846e08d413a8200a763016402f83968dcf0a1416986e6a75f17642ed80d4a5cb02bc03e4a8ba5ca2a2a9d6c4f50a2930562fc8c148a6f14dc2f453ab859605129d4c4a509c52d5e0b382e296a72d4c24b849d16ad4e9e304853e9b2312646c853a587da0fc44f653a389ee06dc28b41a383460802633c1450282031467d4111805a044260bcc67182d4e862558770a17f0b4c85f8620a73f07ac63c539d83d60852971d2e3143d438e8718580a7370a149c8539983ce04341625379835a4de2584c6310c5a2c22579c62f0c622bca9cbc3ef08292b9e9c98ae709262b229cac5930b1a2b2a9c9c48f09322b1a7dac1e70f113d0632481449e7b0b4c9094e139f66384c79e4e2b892e263a70fce051f6a38ac1048f4e9c0b3814102820b1c3d381670282071e814e4616982c2a6e306b49b8534b823a4d2a9c7c4c509154e360f582c0a7173f0c718820b1ea94e268908785805a1e129c3c5e50a2922ee00f88baa3af17ac8eb538586ee4e0e27a84c2a70309641004aa7954e27220f9c57b03e51af6011801f0c6627b435e809b23260002186c30d06e14dfe20a85d90bce0fc4597819322a34544158537d8bc6130a978c3ed25e130ae94b8bfd095630aa373c6e7051d30566338c14a6f70b4c1755379a426339431053779fce401c32a900aa1330fd408e909926eb4c042465099890e12241b9811d21314dce30493650bd14dc65298621157d4b7e22b92dea6df06b4310536d85624dae06785e8a6d3023c04682e2a6cf3f247af82051f712a9e52281eb154d4d96145828d00494d8e12f81d8a0c717e4831519f8bf2467a652c2d321823294162439580ee0e529b0c5e7055928b62f88a2c9e2b3f9c7e482e71e294d7e16982c0a6bb038c730531188964c429adc16505554d6606380c90bd14d5e0719154a6ab0a3415653538c420b4c0cf53519b1a366a9a7c49324712e5e2fe8b96932f17f44cb534b87ea1222509c60f1b36284a60bc5fb182d37a62f584371bd1478653483c114b545ae8f0916aa6934d2c9a4534d836636629a5c43717f54d162289344a69311145e24b6396c6113c21c8b68a68f2fc421c8c1c93cf111422c89e6a68711449a15345888a2f329a1c445179d138665f84e0a683113c52d4b6397a2110c5b1533f89da423a3e9c5f90bfa307a270c3cf08220fbc273864707221f4c27052ab83664aaa99ec1e7267530562ff8c14a6770d742c153398ade14e27b1c5d908213d6e79e8f630af63d6a99bc4ed0afd15262a48c62a66b154c2aa896ca39f0b448e74bef8c5618b45f7533397ae124c5c45331946a06cc555532f8c021d0432b532da24a1962995c6050cbe1184994c5630a3937c632f84611be14c9e18d85571bed36462f58d90a64b124c5d352a7a54e142243ac4f910e91d063a08428a39b16448e651f18bf247c24c1c49713054c8e24b8a7aa39b17b40d9866720df42cc8e64a4194820f126bec0ad078d3376309906f1af911e623c86e2880b2c0c34484b6852713b431685ed07c2196c3b086e319ba10141494d038c020f9c2588d0321814c86614849117bd49ae4ba8493133147fe8ff8c508e4b06cc93543a9894e307a1b2c65307521c941b241c3807a070a935d26b13954ab6956858d0b12289267cc17d087e33e298fc4ed0b014c7624b8a04a50318b49405309892e4c225eac497091e2f5298dc1b3226f44dc6be46a18d421d7a911cce505214866372869aa1f30ee487c837887970f2c91150e9a1d215fa511c40d2432424a286c1b30a1927d64fa8a22a49317b49244d5981c6356298cc13f028200e40774b65889e10e45b25063a172418c32c53178202135287ec5eb21f91c160be87050c794c561db8374a6270ec41ba474384d2254223cc74308f1415e00a9056973b18bc3168b9ca6232f3c21d8b60a61f0f045b0530d89e64c2e2ca8514a5df4bbc2465309891e2f5a983c499092e2972982c09109894c0e33787b90cad31b6315862d18d94c061db8372a14f0c6485352ff893a2ea297ec499171144e60718d128d97061432986cb22714afe323851aa4b3114493950ab89e6146255cc5fd157134d685590b899df33bc2c9858b140533be5c3858d13dd299e08692be938b496453389c48b7316e469a4c398bea13cc6774b5396a612645ae4ab58c5a30e24a1cab50dda0a3c2e085bb12854b5696a866ea5f32fb42c68a0480e7165400b807324692f8e22b8be2a5ef125c2488c2aa42709a41745057803e03ba798d0511e62133c82b4447a426111c22b91b117a1484e97c921325ed4bee2478bd8a5f32f1c5f0844116b94bde5b8843518114bd625584a917f54bce2f5866ea5e311ac20852ef876e1312976c4110c8e31d2975c45715254ba64a8855914b54b9e2f5909c94cf164c53352e58932123c53052e3887e2842970c43f17f94b7e222845916c94b7678182e71e9d42ee2f890ba956b1e8455a5235a46a0e5a96dd2db0b1616344fe52db9466164c5de52d998d6163451b52d781ae40ba959d2b30b1616344fc52d5986e163450c52d398d2163451a4a319462162c2c689fa946328c42c98bbaa5a3157c21052cf8862105a912c3df0b8e)))) (q (q (q (ReplayFast.packedGroup 6 0x77c6e78dc9053a37146e8814d04e20a0418180070612421486a8dd7099e0deca3142718dae09bc1398dcf1b8a077c6e4829d1ba20534056824104e2080c1cf8043220a442c02a857d1b9509be13781df1b9e372414e8dc505ce3742137c6d70a420d0c12080ad073e010c63f8c8304de1b84198871d220a1a2c346872f0ab615743da85a70b4a35f41e48499250631f43dc86a51912442c16b84af21b11b861828dd28daf14841a18241015a0e7c36d86d70dc2441437f869705020cd42d38d7d07920c0c18484ab06f6375ca31d3011bb951860ee945f809e371a298c527060a0eb419b42bb98e20b0a0bfc2bb05ce05340bf452d8a6214b2035c2cd00d60512a2ed21319ca4b326dac5910b1e27f2441c45108ae2f6a36ec6dd1b6921f6a2e888301c621f2a2ec0df01c22702a2dd45b1d520e1c6ec545b87160df46eb4f3ba8b63cec11f8f3ea8b708ec1228f46a8b30c141405457873e13441a083c8a7eb17cc2fb8466a70f0df49fa48a781c603844534961856a4e1c0de486792c205f40b8886692c325840b78872a8ab034408f545383b20ad24a5c94b1266258aa28c2cb01d9410e1a49042970b02d4026488b893e12845c2417782ee222a6f4c5fd1bd14e3e318862d101d31d61f084370811211663a8d9c9053116c20b4827908a20a42478826908b124c24c8844a1d314ec2a34477894e1dc204bc35f0b1643a423b4093812e024c02f805b271d513e02c805d0c8e192411a4e658412081c7324833893a124c419507f8b3241fa2edc5db0bca14e2911c285244551362ca93b0a25344a431051bf8bb646faa25cdc70a06374a427c08b00220112419c84f106551268828330a88f025c04984c4a88b09fc116484f9aa6213aa21c45f082d47e62aa81b123f2366a8c8d19125715106316858b094219baa1fc235235208daa02c48d280a121aa12c63b264b1554a1252a3a546125424888aca54722bc24f8ad29163126425088b0984f4a8c9928c26a3c7165c8f140b1846a02c403d543b89ee06dc95c532d85a64cb49bd40dd850e03741485437893619ba94ec31f21254a562f985f71556038c5f8515ba2b617142854a9186ce14ea4e1c94f152206bc4e14a1ba53a4a5450d4cff8b8a0a3a67ac5f50be615ba661d4370862193432285f30206041ca1d845108ae33fc6618d1505720a7c17e804f016a33d4026943f06ae139aa1fc5f50bee2f6c4c281b114e550ee08380d7287617cc1ec82b919fd50eea1f943a87b3470c9d5438f871e02cc1ec54298b2250a2a1fc5f308a2038c07088a49b4308f40e64d09886234346d08d08a87b1c543864da1899a13446d052818b124a02a1dc5f30bee29f406f88f0a87323c407188a4a86f264c2f98c1d0bea15546065435850a07ac163543383624d42a18c5f720fd50be0d79174a857035ca15542d8bee0ab4158816326da03faa15cb07086248ea6c2c48d1b0a121aa14c1b3254d509e01c8080a84b06c495354238c9e0502425c19310954aae2fc85912555507e31986508e830f84300861f095610cc3a052e580664b926f7c03b192d35e61f38d788dbb507c36e8dee8d6f082c05286b6a843165428d541f826637baa0ecfe30a4a3e52a0dc36d06214d862ec9360a83305340558692a82f096c10051ed8bde127c3374ee98cbe117428e4df5965a47b460f46bf9ba637246ea83ad03060c1419e86be9bdf37d40958dee8dbb04c477445478a8e1b744db54159356254c0d98946a82706b40d78a9e8a8f504c4d48547135d504e2a7855518a91b7662e854b18c519de2ab8c5c82ff05fc33b86dc854b0764152819ca8234d6407540c181820452a07c2cb0281066e0cd853303b10486237812087b30ec41ec540d811a026c1ec540b88ba4332a04c35d090d501e4e38b0713b150160b0811e9bdb01540298deca80704046e754018716339c430868f8d1e1a1a3d7c0b70f5d4ffe01b81c10376165c28a53fd8cbe139a28bc4f30abe145a48cc0b512314fee01a80eea7f3247c1988767800e00343b34917922e2cfc0b888c2922f05f40b78916a7ef09548c784c0a36b46d469584c28f230d043c845a58b1a1692954c3af0746134a891c0e322454a9e95485b7254d4aa6954860ea41b039424f920ca7eb0e741e353f38c8e46329f8c5fb0b3a195a38cc71921813b1e76382091bd54fbe17081f0a7db17ac25091daa13b17ac250909ca7d7197c230851ca7d3162c4bd510f8756443a9f3c39f083a443a9f2c0b70df7059c37d53e380ba095c04f53e1874a0c24197478182b21e029e8d3d10e054f7e5838d579aae33529eec5fd1b454f6e06b8c7aa7b344949bd53d786f60dca9eac4990cdd4f4e1d681830d7d4f4645082c3850a0b0a6d3c4571b4d4f3e1f08426a34f0b2c08f5097a12e469a9e6c631050a196a9e5c6e50c620a14912865a9a7734ec30653c98e6644f29e3c597278b4644261406583420802014c02900c909ce1208272a78701dc3ea53378b124cda98fc589263d4e8e33184e4a56b16648f150938b12424a034c0a500d148be2cb93a2961318ac58451af8be248ba883c03f235d202e0a6880a8d7f149c35f9106a54300dc8644211a56a083e31a820f04224a8295ac66f0cce1c0c85992b505d94a0e2f69282999b134c66690c0a78309dc13a809ea77f124c3334d59a3960a146ac4049806a) (ReplayFast.packedGroup 6 0x37841d680851b820544029823901761b7c20e8ddb060646b46e643c58b62375a181cdd10396377c2998de11baa0eb40fa82dd94f2372a0fac0851b82014c01f82bd101637120e5c10d1baa021400c80870a8a072c12f81f502eb0e6c1cf817483eb021408685450396097c08a85351b8205440298dd5007e08e405d8021002600640438c8519022c0c84d87811bba0eec67984c683974ebc2ed85390bc603520aac14b1b89054e33990f4819f1aac0fa86cd0d4e34640c48755039609a416e4085810a0336009808f0089021604283031ba102160658dc30176007c04283c50d5203341dd83b902aa3772066c3c50d52021408a80cb1b861a2c6e480cf019a006400f8c85190212e428f852d1baa377c2d9912f02a608e405d8021057a1694344c119074a11bc1bc8dd68b67021c0ef839d1b9912e62d9808482ab375c0aa82bd225d0f1604281150196370c0a9868b1b920104029823916060f1404280cb1b86054c02982390d163724020811516060064043839b02eb436404f41158032021c0508147013e0ed46ec40858196370c0a980bb0032007c0438de10e3602840a3809f1bb20ecc1d88dd51bba375c32a8473010a1c9c1b4912e810b051c6ec83b31bba0ec46eb8473010a1aa43448115097205d46e2471b9bc21c6c6ea868b1b92149c02080cb1b86014c11c81530d221f4400f90f5225f08046e550d9816e3762122c01f03b108e686c8239003e08046e582450ce914de0ec85350a6d43666e482431b9608e400f820099e70fd49b94cb181fe37023c7c14f229d1dd612584230a4e43623a9c08701fd1a366ea83390d1a149c6e4912f0ea51a366ea8305073e0ce419891050e5e1d4a2d8cdd31baa0c141cf804300be0ce40a38087076e16c46f08dc5016a0e741b391a904a637246e58dd10a4e0534a2483828b630edc043855b84aa0e72159c51f0a4a377c1ac82b2866b0d5c05c804c866709546584249829e37120f9c24703e5073605b804c82bf1f4487a414781563712043cdd5010e156a07ac33b0f1d021e0438dd9073e057c6e0815d1b86014c0a380f51b9201046e280ab02c63744124910b220a05946ee809b01320ce413c8ddb08320cd4679851f0b6237820afc0871bb20e7c07a8dc90082051c0e68ddb1b8a02ac0af84231bba059c0b08dd11b860924029910b220a156c13cc33906b2377c3ba8dd282bf021c6ec8dc501560e7c07a8dc90082051c046868d1ba2057c6e18053066645e4885910504f20cd28bcc0f51b92026c12582431bc2460c6e54333839a376c07a8dc9011a0cca346c0871bb237141cf80ab039a376c07a8dc9011a092400283338a4a44546ef41cd820a3712043c0f51b921a346ef80871b9a51846e291791bb607340828dc0839b021c6e683330d1a377c07a8dc902c6013c6e88dc70492060c9b581cca2f3021c6e6835517090cce360871f22f61a346ef80f51b920ce41aa8ddb1baa374c29291b9083210748bc8ddc810f1a346ef8dc501ea37240a381df047a02a4936833906aa376c6ea8dd30a4a0c149fc808707561b046ee871f02ca0ccc20e8dc0a6d714946ea526d81ea37243468ddf03be45ee046818f0d1a377ca25940d284226a28bcc1651b811a361ab855b811a0132043c08701ea372429281ce82b702a46e240f58d1637040468dc522f2056c6f080f5011a377c6ea85210ab5056e07a808d0132056c0ec851f0a6637542adcddf1b8201140268dc5006e0ce40828dd32896376c3d783051bb20e7c2ad415b811a056a07ac68d1b8a023407a9179820a01341ac8dda81eb03d46ef82811b9a07843bb8dc68e370eb46ea421d843a09f233ac5a71ba112de3458281816a01146e08dc50f6a377c00b8027006e512c8bc8dd31bbe37641a48dc5016a37541cf830505021c5c38d86750d120c941bd945b26020ddc6ee846f099e108c25b51799b8a1ebc00446bf9b8a02ac19c83591bb6374c35f9457225f0c14055839f00861cbc34b91050662147c6968dcb00aa091c3da86928c47188c360871f083a46e2004c1051bb500160ab803f0006442c36f8d1900120742001c003000a44ba87dc23904a237240c490d983a219cc87d47b582961ed286ac0cd26d51ed66e0814d055237421e2c39f1ba90e7605a809e87070154122910a85030cc4140851f0a4a37846e4815b26c50c1e3528383060e37321c1c3c51bba0e0c6e980b501560e748d680451bb6004c3c8872f220a4f9c8a68dc0878b0e0c055839d099e0f14397910527c210648d68dda860f0e74055804300ae066c1838ddd029e45ea183c307029605246e08cdb1b850c1e0cd804300ae0e74055914523561c2439583070156515c6ed430786b237543da84c9009a374c04680910f5a0c1a0cdc239047608f41208dcb1b92066c6f05085847a0e7c02180ad07760ee46ee8dd700ae37140a784cf0e121ed639586a5073e1bfe1c183c48dc3372c6e38dcd045a08140f0893e895f0eac2578ddc8ab7156c19846d7815a0f22352c33b1ba51a366e0868b8546373a2add26d0ab5169e14e8dce8b4b01548bc455d83be076c6ef8dc704de0d8c6ec426f8a4e0eb405680071bbe34046ed8dc528ae0d04137872e895f0e941cf8dd71bb2017c9f243f7a0b626da181c29f1b9d09c624083f684df44143708330800f0904056839f00860d0c36b826f04e6)) (q (ReplayFast.packedGroup 6 0x93c10e40858172215c6ea83ad0012377c0038dd91ba60cfc18283310e3e02dc0218dc51a5a372c12387b50d26056c6e682511a560764042922f04f902e6004859b109e000c29e80b9006e064c01284f90c1214e205cc59b001214f46ea83ad1bbe374c19f8305066244140218dc51b8e12dc6e6815b03c21f6c3da8241221502160048ddf000e3764a258dc71baa0eb46e9833f060a0cc438b911b016e213c0438dcb0dc206141b382510762375c13e820303e5001e6ea80091bbe001c6e68b851baa00246ef80071b9a0d0c0a38dc51ba6033c34691051bba1cbc2d893871bad003611e839f0686149436b872f220a34643c640099baa00246f080fb1b9a066c06a8dd9028e37140068dc1029600fc1cf81051bb60d64a018d011ba6371c19d80852216441405c80cf05663722042c0550fae372c0ed8dc90a6634b2004c0fb1b9a37140068dc10012375406a8dd9019a37242ae808481f7213c08980fb1bc1044e06a8dd91b8a021c0698dd5060e375a07dcb851ba603546ec8dc51baa1a3418383c51bb903561ab81cc81a70ee42ad40d19b8a000c267914d1bb9033e1cf833b046103361ac8dc5060e375c1cf91ad009a012c05c8dcd0122374c00b910506761cbc9eb8d7c810b37540038ddf010a372413785271b8e443468c86db04e60b9454d8dce810b001c6ef8359010a1b6c88280b9873e0134025808f1ba6005419d830503b2147c19840859b8a1d3c33a40839b8a0e7c1dd8ddd0d4a133c36b40199baa02446e480191b8e42146f080071bbe1afc0264019847a010c0a3839b012209bc6f083b90776375c6ee805706121a9412493f9221614948828ddf065e10643d88dda801b000c3a9400581720cca001c0211baa00346e1800307360eac1d281151bb9000e6e2800501aa000c6ee80cf01a237246ea80851b8200fc11c801302960462002c01901a237246ea80851b8208e404180cd1bc2149c0028dd104a609646e68dcb0aba4464360871f0a62374a041c01901a237246ea80851b8202ec041815b1b9a095412780fb1bc2372c34c852702bd033600c80851b8208e405d826104b637446e58157237900660688dc9000637746ea80851b82021c20e8ddb0032051c0ad80cf1bb2373404e84d904aa093c25f8de11b96149c87a916f01a500660428dc102aa37540428dc1083a376c0018ddd019a044c6f080d5077620ec0428dc1047200fc8858d1901a2372400c876503a216cc0c18ddf1a02371a089c0d11b9237540428dc1007e08e4293811322161d9468c855d03a237340c1945e8227000c6ee800d1b86008402b8dd7076e044a08acdd7022712141bc40d18006377406882571b96097c6f08055047209446e6815b010a370401f825d1ba2055c349811301a6027404384c681a700346e18dd508de12141b48dd681a3045406881531bc103460068dc301a6034400f8c85190214da0a9c00d1b86034c6ea80850042004c00c801f190a32040ec93730a5e377c14080071b9904560018ddd0032021c6ec83b3016e027a067c019010e02840a3809f07663762001c0031b92033c12e80851b8205646ea8423047202ec08a86df00aa0b7208ac01f0229033e0018dc9003e033c0ad8dcd04a20456122851f03b1033e6e88dd5017602146e087810d2a000c6e48159084600fc11c86df0706372c12b80d48007033c6e68dd5022a37842938153010a37040ac8423047202ec12280030dbd054e6ea80851b8202ec1278dcb02a61e0208ac0cf1b9a02146e081591baa108c11c80bb04aa045436f80d5803e015489740cf810a37040ac8dd5007e08e4009815b1b8a033c6f080d502331a4c082871f1bb609e402540d5803e0352067c15b010a37040ac8dd5084608e4293855d019d035602a94171b95033e48f8767066d003606a8dd1001a37340678dd5095e014c0e58dc9010a37040a8800d1b9a056c08c851f2226371c6ea823901761b7c3b2841d03be376c6808dde81ab003406a8dcc801b00346f08019010e095408a839d001a37840428dc102a2014c6ea803f04720e6c1dc83bb076a1a4c6eb8ddd1bb21c7c18484230d4a0cba08ccdcd019e375406a8dd1095e373406a8dd102b600346f080851b8205440298dd5047202ec36f84230f16377206ac0cf02b6007c06a81f5225d03566ea8019010e05d2067c15b001a37840e58dc9010a37040a88dd5047202ec010809d04c2096c6e88dcb057a033c34481f4801b03546e6815b0019035606a809d1baa072c6e48527010a37040a880bb010e093c1298dcb1ba2062487d82bd0eea10743a5800d1bba376c35c8147212a37648ce8118801b37541d680851b82054411c8053007e1a4c38f86910fa2072c6e485270eca07442ae800d030637341988dc706720dfa06acdd5075a072c6e48527010a04346e0815100a600fc11c80bb0032021c63f8c83051a03541ef82450d221a4c36f87650fa21c7c21184250aba07446ee8dcd001a060c0c58aeb06621b0c6ec834303c909166ea80851b8202ec00c80870142051c04f8dd907660ec46ee83a71bad072e00f81cb048a056c8d98dcc848b0434181824504ae09741288dcb1ba207d46e6424583960912181cdd5010a0064043839b075a0eac6f08ddd04be027c14680d507ea11c20e5c5a70396377c181814702b6376419a8dcc8607072c6ef85331baa) (ReplayFast.packedGroup 6 0x13ac0d8850a92cf3634306495592aa3cbc2658f3092ab133479847258e4a25540d781b1139515ae2b58966987f39940014c359872076260bc0550476442a5b8d2df087e2dc2284c50918dd2f8602a80511c312da696f8b6908aa30225e9c41908363b725e8c161076e282c0109192978f01dc2cc923496e716442c789f896cb06c48ac854b253d2d8e1f880ea8a17152c2854b5d8822178c95c417781be05da5adc51d0862250a59bc5ed250105de85a8176960705c406f8b07243211540854aeba1ae2c1a0c6c5eb03192b262b09172949b0b4c5264ab997da162c5c44a9b9ebe3f240ed8f9e94fb07846704a7181520e7252bc4f301f50bae9e882ea949b0bac5268d9a94ab162c53448a7914e23cc06f8a7e94472c142c58acc88f3043c23c8b0684bb051c12e862292cf00248044943a23e35ca48fd43901c2037c53e48b981be1e0244ecac9093622aa41dc4990942244a405ced91d7a140c767419d81be127c0ce85c721751f6e8308d168faf179415847d1850a1ed60d886988f63127c0728d3c8f1b2fcc24b8c508f0305bc91147758f5e0e623b3cad90ecb22d40728a428eab3a1c78681011d991d4e0d391d88e9f04ac9bd474b85a647c2393c10d1869109e1f384b1084d1c7e6158c3e8a93163c2a4471d8c0249a238dc58d27391bfe2498d788dc31554a19468d803e1a3236fc5950731138622d84e08d9b0e948b046c38cc6138a07ac39f01e91b0602c91a48d7f0ee48c146b78832443a341c60b0d051aae0288dec8d5317bc55c46a78676441a146c28d26d91a9616493b28d33162489b46958be2250a348c5ef24a51a3e2fe92668d1b004c84c468b8b1a4c6a344c45725c11a0e2fc8c168cf30f145b1467588962d92145c28b253519ce2f585f1151d19ae01e90c88cd3029434146238bb246ea2edc0e901ce21d22e4c35722d10f7622b83dd21bd16f62558ccc8b6713fc2b345b1a14646022d3c195282d169622f8cbe8aef422c1d9808d0989046615b81188abb18041698ce1224a43022adc4f32571154e63382368a931274643419d8bde067229ec0e11a7503e62f591da81ef03e407b88848a6f17d48a0453182de417c526937a8a5f2714616452d8abe450a284cc630b3a31a21b6c59506da0e5a25fc3b507b512e60ed86b6896f053c0a68cc8895f018c250906d043510960d681af15390fd627d8200878f11445e943c588b211142288b5a874f4c445b28b5d08862f1a1cec0550cd10e6e24d92ae872b498c66b42b1855e0ac412e8006870711742bb43698bde2cda1b3c5eb22610c260d88308866f0e7c1e34335805a0c8c3478066861317c4335863d0d661bb418443338b2206cc3b186e5061333fc28443079b1a2cca181c5c526750916021824485f710f48c042f985a6187a16ed3a502790b061a983d681df116c07742bd81be038c45c427989d6180c2e44125823e04940b0848684e709cc13c8976856701841038e128503295418f8a5684f334a4139831912d509ce4b38d2884df0e7c3ad42618cce16f4283425f863e288a12dc5811a8e0b0212bc51509ea48d203dc03900f5094e0d885551b31092e6158c528013002412585530a9a3152125c54918b9072e0d881cb05290926224834a848b51641d68678847300dc02542318c6230b210ecaf50a3107d63b186e5215e14220e8c5f12105073e27985610a31072e6cb850a833b127c0708b368337008400b80ea83170384071889c830b061407080e31145061647780df14f505d60ba88e501be29c20bac0e101c6226a0aad1b102aa114422b8bc6801b00347168e07040a388a0b3c92b01be2aaa0afc6470c9e0be20aad1b102aa30220adc3cf073105568d8844b17a1054e61492f51879051e2ec85e7055d046633182cb05f5045608682bd091a0d74881411385fe0a3a07dc5970985034e05490f681a30f8418f849d080d03360b384c481734bdc97d8be0810f02cc03c40858b320e52041c5e50bae0ab200cc2cb05f900360068fb704123d42006c20b040e3d0a004cb7319d22df2003c19d03b1000e006851f010a000c0698dcc80070214006851f1baa001c6f080091bbe213c0018087003237641da809f1ba6097c12d833f1b92372c3d781df1bb6188c6584019810a003428f8dd5000e37840048ddf109e021c1cf83430032097c04f83b90106375c3978309289102160048ddf016a373405b8dd91baa0d0c1cf800d0a3e021436b872f220a033c6e94085816e37640488dc5010e132426784c51bb900366ea80091bbe213c6e280b91b921494042808f0122028405a80b70b6637346ec800d047a0e7c1a180d122da4fe2042cdd50012377c05c8dc90a4a001c6f0884f1b8a021c00c80cd1b9900666e480071bc200246ef884f010e077c042809f076a00646ec40858012377c0ef8dd50a4a001c6f08dc504b609846e58dd1010a4462069cdd5000e37840048ddf109e371404380cd800a09540698dd9013e375c0a3839f06860eec1848ddd0662133c882872f0dfd02e60038de11b8a097c696936321ca1ed46e580151b8e011402a8dd5008600246ef80a1016a02dc6e68dd9047608140f0839f21ed021668c86db0e9d001e0048ddf000e14846ea4007800e37646ea83ad0012377c6e9833f060a0cc438e87d1010a372412580b70012377c0e790f503be07746e58dcd1b8e))) (q (q (ReplayFast.packedGroup 6 0x2cac2c385950b2e0c1c53d8aad155229a490885f922310c1e85c8bf3179e281422281ad060e2b6285cd14f034e2f7622887d324f92cae89b82fa92d30bec2a2896912a2262c22880e313661a0c91f81a728424fa485a8bdc92d342d44b482fb1656161c9638bdc96570bec72a896992d24ba417d84f30a8a14549858b2a92d3114422c89689657161c59550b5931610dc4c9486d92de12844364c73893a21aa5eec951165725ec4dc898b093a498233ed0f50cfa153c6238b2b087a304a595c67d21ea153c63285f9188e0bec2f5854521721e5c5ee81a716552f76630862d2842146c5db858727a919f64c08bdd0cf9260622b8445132119f687a82fb0a8a19f430590630a32146c21885e30c8e193c20a816318e60ae466091968cfb43d44c090b50cf9418e899851897bb069c87a8b2b034e418a158d30b1922058e2eb85e50bba178c2fa82b1018603fc04c816317b919f64d189510cfa262a831c95113720c1c4ae467d8cfa264a639c9b918e6418a4dac62d136945b60ec8251045d42d62a78aa317d642d462351579346125c4c54b2b8a9e2c04551830718c9156659589448a9b15344b6854f16f115362ac854d135d43d617d85450c1213cc8ab851899e733cc87a51618fa630b28abc037008a37043db853aa29f4aec17d514183ae16ba89bc4f30a8a1452898c3bb09c944be24a84a1173536362a293ad0bea213c28a85e30bba175c6c64bcb81ce10524c0d12f130210f45e5512f889210dc601854f13212f7627b81d901052f2e5ee854f130926065e5854f1301449611c851aa23f12ac9da4bc9888a11445e45119893a30b2889c2d32471443e24e88d8837f008c00b81bea21b051c003510ba1b60edc884c3ed1b09441e0469304a20717dc31983ed0bd12a5e5368499152d43ee9e487b8a1eb260421e8984a1bf01d491a50d9898a058424650d787de1042664c22f199208ca69ac5f9091e12a469a50cb893a49626c6c66b08290f1e6c683c6a0d3111422b8c0aa0bf0d7456e42fb8c160bec2a34501a0d2139a17dc2fb0c1619dc2808cdf0aaa264c22290cb1316116c4c9905f0c1215148e3899d13721e5483092c90b3644cc29c50d58962459a865c3e101c617f48c087970e66102c281923e8a030bec2aa860b1346264c865898b19be15544dc895d087a17f485c87950f2e17ac18385012795432e305843d216a337a864c5e715f64d926d3c457088a301a23cc3e708f112be2c984ae88f3125423c4d03892a340a6d1c49f23c936463108ce599ca338253ec0d7255a338c8db42fb981a17f417d860b0cee29f43318a9d20be43243cb8be70e8a116c36184e7094a0f3c5d891c7185e1bfc62c4a7d9352417c3d086fd088a2d0c62f8afd153a29f418342fb98862a744d48da7181a17f421e82fb15fa1e5c1428da30dca035c9668a2515fa18c46718bb1236e3642864ce1b15f942d624b9272a15f039c012505185a6418a62dc62b0c5a316a6d3cc4312362bf454e8285181a17f46d348c985c2027a462d051118a2322854cb7b09da002c4b6453d88a214f2851c12b18e9426e166909980ee050270dc4511c35425e252810d21b5422e331801883ff08cc0cb8cc8834306840ff47058b221c12842c5f720f9420e0f5931ea0f311145b3506d9e1a42ea828c49509422d52462c493118941260f58940992f325c273504381ae338a66eccdd15492dc61668b70825f04bc117503d88621042814c5e30a8519f668d867d05f540862fe83669f6f474c8e54f5d82de037c8ab4f43a81a1392786c58916f50ba617481e704ca4192773c599246115262a491d488fb0b3403b93c302860d7423e4b718b3201dc11a4081810200e420a4b6996e22da2771c62d16f53b2e86584d69d7b18bc83c4ebb81d603b406484109bc7435407f4cfd99fa378a191c30506453ade18293d29ccb035c8be4e2d87c20da2711cff51f3e149c8054e1b81c6368a70ccf011ec2133c7ae4e07997e131a6ffc5f50b2e427a6f9c461219937b621c913c86e311bc1b84de18c5e4efa694cd291dc516c621e85b09bbf0b3403b8599046d377616685972441376e2c784eb212d37666948ee09baf3d1430e8f4e992316548ca46918d220a442e085c7192137562b2845f25da14726e9c51d0bae14626e8c5d908be42a2385c70b266d286e0a2864f0731270e50d89c29b9f192409f4dcd9e5e040475746778cee4cd45ba8559135119de5be8677136d372e7738f3302023ada6e4cf3309a2414a6e3c2051bfd371619f90429b8740f4824833b20a1370629982389b330e2c016833b060a033ca1e832498ff31fc067448180a2015c6f9430d89020edc1864d03821e340a6c6c43717e535f651b8269169d35e61348a349a8f015402880571c3534f659784149a770c141d64d299a52108c20d901e9a53408420e90289a173aec77282e71d950eb602183ad22111e3e055878e990300dc0e084f327fd14d63208a79046514ce01b8045011e43940c98c810a6614d49ff4c81806e011404790e5032632040e04cff8b32056a679c43708922642674c9250b1623721e4c3a30791333601b81c0975f17c40d88baf04f1332601d81c0996312649484c8782ce2c2c5a68aab0f0231ba642cc43181a12ac62f4c83a3fe312a41dc83b11ba126c5d44c818ac2342a63fc81b0f651dce02987728a17) (ReplayFast.packedGroup 6 0x310c2c78ba880f348d401c808700f20e44048921c9b6b30fc7314bb59b6a2ed2828cbf3206e414456c4b5596aa127c2488908a5d32b3424e8ad8a5972bdc24b8ad8a5534c24990519f93c616445a1491582fa05bc48a44ada55212b48cf40d3875e034a765c17d1d952ed65da859314514aee24e8bb0a49b4d0c9a34f219d3a3b940808f20985730ac51a43d587aa139a8fec491093e23d2809d24d23fa40541a09012a3fb0cf41a3901c9f773eec7b282091c6d40ee81b8497190540de5f99035a3fa2fb2188c5e7062140c681892bb20260d2480e5031a0464b2c813490b921631726e2ce3f204e0e2c80c4dc38c564c0a1a2cdc3068a4ba481d83412069370e6e18dc5206e0d0c81852e9868e0cf4823490b8b1e2efa058c0b1045d23c64858bd9092a23c2766c1051d994b862818d98a5970cec80c52bb86860cfc80a52b18cbe107a5ccc49509362e62923c5ed248d416697784889857164462e471f8a124164125cc2b04961c7c2538c20a403111422b8b8ea3e30194116512f9fba3ec40ed8f7c90ff18cc320887f000143862c489a89a7b13cc0b14b699a7a2da2612cc2516f534f696f8d3c9a8740147f8838b1c691c2e385917487670ecc2714d3d88aa110c60443a98b2a43820a9c3a902a50c462f28310984b48045bf490b893e12444854ba187822efa0a9cc0718a212c40a943a9a5ea0ea40a94b9b8d8e07925c5c6c503c91a86350810a96ab2f5c24a88ee92d325a49994a6181d231ea483d44d171523664628a03120e23645958a6123de12544704b2b971a125446940b381664642486cc251736123c5d249078926128448688f523de241a46cd12f11b1240e24c84930942240a530cba116aa47bc5cd40b3a89a16549cb9235007634f4a1d8079012202cc1bc90ac913713c42ce927b083214a2443c89b09422982440c8810942124c4434881910212544f84a0d941a128424988ae941b2b1c24a88aa940717f45ff84950926234a439c873092a266243accf110ea4dca127cddf16e2093c03249f78c76496c595927a8e9f4e6c3a78b0693d327dc5018a0d214e27a2130c60f0f2e1e643b182608b87017402c8d42881b170c2064c2386323b8a5edcd7308fb035c23e4bd589da47c48ba494197b62f542488c228d97322499b8941048e1b2a957c64f2789209e6a98826a53f308c24a890ea53731242208b58a523182c2b6509d8b164272940c49d178134462c689c695bf12744f9489b912a124c44d4727a76a1c9c6884ac5958a126456f527d9146125454652758c5a13b4965865aa49718b42f5924aa4db16548b8d171284149a61f6937521b5266e4bc8de11335499e0b791e4941f09a45075253a1e248fe64f8144a4670054025521981d2039c57a51ffa3224ae407480e7289a2bd2499c933129606bc4de4ab38b1a278a4efcab303d6277a8f8c1a709dd235e2c5888091ab235c46a51e5918205f44894ff9865a3fe245ec8bd02de48cc59c51db8be251028eac5f127990f2605683c8884f180421345078156141a8dec66309cd14d632185348d1b008434651bb89ea4c2a240c05309010ef611b83bd046934fe3218033006a05123c8c5f1279503de01f80f6842317c410844b9847a12e238cc62d1a7d09862f682608d4f18ac38c425f8b1e097a124c4970491029e05386a684af165412b42798bda09e2159c265056505fe054817e812f124c04b4507873e1e420ccc631033113be5b8933d27850c4e18984ef0a0d22f645e817d121d298624a8a60a1bf005c86f510ba2120dcc04d80f3221522ce45992e6a373230c2508b248a7b16fc3168bef0a7a24a28d9cb0925cd2f164718495178946c6247849b1209306e21884e702a92f6e5ea8bda974f18b45f78437183522ce17d86310b6a16fc31688b30a7a2b5a488d2b1122212845d351a5a7560314a074a77892e267a1f9c4f907e6506a532ca65093a29da8cec6470c9208ba4b4c49112d1465e20a85e30a31443e42c8c8910a533162c58c3691d7165466248d7891e235a445c8eb1116443a44bd197112e127444a5197893e128452e48eda32e23b424e88daa32f127c2508b86936b18ac4da51958c6614da8c9c4a11235460e2228a84887b10f44c9516d88ae310a658ccb111de126c5ef4cb1892e127c4894c499726162c60c4be3a2da2e2425088ee979700f420b444997c6112493a4b8b8bc62f2c57a48eb911623aa57cc457189128864fe8499144129ce57c849915a1298e9838a73093a298a58dcb1b11e612744704b1b893e12845c548b79636127c24e88b690d732c44ba849b10d531ce2228ade92234ac4488486d90da127c6394c2589261264612517b96b21284467505f894a417a8bcd17911ba124c4845179894212545cf517381da000a8b7d1a3151945b624f849d11b9453e2df8406a26f21d429d49d78c6218b44eb51339a5a45b288cc45115711d9e3b38294a1eb262c2a78bea94ab295455250b9807600f40a24c6198c2162c5db421d81ce03a410e507d835a28126c6ca43155a414452748458a8a1654648942101ce363233fc4990cfe1c7233ed42117811536331907c860f0c1c97e8bde860f125c97f42fb85f6151433e830721ea1534422882908b6191c27383d5142d2cae252940892d312745cf430792d2153c1838beb18ca17e42a78aa31c362c02183c96905f6)) (q (ReplayFast.packedGroup 6 0x11b69d4916686974e0489d822e85df18ec48642e18bd619bc07c8ba6843b4b9c2da860d0f2e0d2c5de8c2317dd01fe04e90bc80f701fc0e7807b05de08742cb8a1500360164352421d80fe0bbc03d82fb08da0b4416f82e10d0621ac29e80b10c1a08743cb879507da41644509061021a22041618a73158a196430f8c82910317ac4a7453d8c1614f2435c6631b2a1f5e22d850088db01fc177807b05f6182c2368d37032245fc1e385190fae14f403f82ef08da064403d917f1a6e0f1c28c87d70d060bec058860d0f2e1e6417a47d788b6381c98e446d80f6422c17d860b08da14f694f92eb20d231cc99e898088db0bbc03d908b05960bec058882715920f1e2f1921908290bd637285eb266e275c4a7936f266a2bda177c07b05de0f1c82d807b05de0bd41e3c5970bea15342ee80fa85eb0bec1838b0925ce2ae49398a5485df01ec17d860b249a1a0c165860d0f2e22843bc88b312d22714974868d263204341778e1b17da50d450242efa5662a9453289c709e247ec6bd40b1a56646ca03dc07f039e01ec16f85f505ea0bc417783c70b2e03ec28d91b50bc617742f285d700ca02c21e3c3c713362eb417d846c85eb0f1c03d899b175a0bec17a846c878f1a0c5d68b8305f60f1c5c18eb285eb165c1648c27045d0bce2f185dd0fad01ee17a807f0a7a0bcc2188cbf039e2eb417d846d0b2e03ec13b85e309ee104c03d86a488db21ac3cb8a1285eb01fc17981cf175a0bec44087970c1e366c2fd8af885e70bec03f81cf175a184c3cb888110760bcc2368597111a146a179c2fb0c261e5c44082f305ea25e407d85dd0a6d25e617d8bad12f1220629e8bad05f617d44cd886b0b2e0b2411b822f01f6178c2ee85d700ca023c03d93c690d72c242f58dad251a4a3c44e886b267a2202564d089098522362cb888d01f514f65d6905b1591068629e85b5034136b6959866e975b01fc3318dad08622eb416f82e1237a20a46ce83f120f10f1e88c80f9078d2eb66d684310cc601fc8de8d9d197e178c07d902900fe2eb48ded3431b5b198c03f8ac908b620a46ce83f11b5a0b7c170907981d600442804dad80fe2b246ce85e301f6116c65f86631b5a40a60c8917f098e4ef26d6c07f15922eb66ce85e30986193c6d640b1a2a2004c0584ac9975a165c03f8ac905f62c2481485fb18c20682814cbe31d672c24486834a9b5b198c17e4c2781f613dc9c04bad80fe073c34192b305f614f65f181a123ae14f203fccef00fd2d4e074814480ff2e1403f49c5a5022fca486cab924b2295246cd179069511b68d992db0bf248ec23648b396124acc759488da36a020a236c46d111906865f192e680ff01fc27980fb03411ca653c94170a851b0e235841701d248f20d0c1a105964b9491f457d8532150a0d0c07f09e603ec0d08b0925660bec2be80d720f24b9c4438db1141915f658492b305f631ec8bc92e683434acc0d08b831165068603f860b0cc642ac23480d509cd045e304857d022e40a40d0421d984e2eb4394890c80ff1b0c305807f1b2a15b498d85e3043a1052361c60b0d8623624bcd2b31612442a46cc2fb0d0618343ce86b50f2e1b943cc92b3138a23644bc49c580fe266e83c8c7a92f32c244408367111b271444693b7262123663418b090bd60d9c4438a0d11b24dbc4cd446d938a4c442c6859326de25e21a2d385000101fe305807f0ada447203fc07f05f6182c23683d7256615b46d6834516a64b9a759c6830695387e9aa914d055521f62b681851d651b0e2cb922c80ff182c03f8d9521160b7c23486c327ca46f203fc60b252203b42cb86410cc60bec2fa856d2636178c2eb81a108d23acc03f8e1f10f94a46948851aa67b06b49a8533b8b2628da4a7caa9138a2a4c9ea8a68929b253c124894c93e7126407c49f193e6126424789f0a66f268c24c897aa66b12645665333961a4ba407c4d61938a2a346f08a68942b03ec90c93c693af275c95985eb143a35844fc49f3942a37844f9520b8b1631aa8b7d16f14f5453e07290912416183246bc5bf25cd223646b888ca21720ec97350798336442a5ceca7b1ae62a325cccb9d173219ba5dec5eb0cde475c3168bbc99df116483c4407880e33bc8eb8bf283a7453c337412f9a5a074c0975321816201ec98fc08f04014c763618353274541468288b26a63715b428c51a38cc6507a5b9c44d23451526228854891632dcc45852b78bf218ac6cd83670f2e22c4941858f126924fe21f92b6916324fc2c98976913b22c444e5311a72a2762984c445183d4c1e98e8a1c9af335e44db52e387960e62870d0e1136506960d285e8812b017402c808b012a51128d8d1b1193d22ce17d88b2834b0694597529fa53e4b8a3bac64f23861dd2982c09b06e54c0e8e1804f046501fe03f84e6a5ff119c1ad526b930249aa97ecbbf00c628d2935c995087e26926bccd79169927be24c849713dd194e06d865292e725cc93552efa5de26a297dc3150d9531ce22b8c72a5ef035c05952f58b1e2e226edc31f1bb54bbe2c7897a816731ec05952ed928a164c4bd529f88ae11145044973891e12644b951b187aa011208fc09b023d31368d8929e924f249c24d8c4ca45331a42c48c5c911f223c24d8a1e9e87247424d8c449e2b48a40a04e63819a3c52607d14d1e852d5e5ab8f4305c52fa66078be8810f) (ReplayFast.packedGroup 6 0x38c7db43cd9ba237521e2c63f0c6612f427383cf262600041e68d38875b18bc3d34245867e0912107c63b041d0e0630085bc869712944aa425f893a097a17ac1eb1a3d07d6276879083af163c53441d3889a453a0bdd4291289025e1f3809681630bec05840f7932e0d9a058c17b016203dc0d49325137106a62c78bc082f702c403d8c5e816303dc03d80b105ea05ec4f981a912f505ee07b80b103ae2bdc37089a2816301ec5d881f5093205ec0e98d9b0f2e1d1437280f701620b2403d8afd160e03e406b845727b630bc69a8381027e043423d41f583ae01ec62141d782f6366c3cb86e50ec603dc03d81d3236e0d2c57e895d0362075c3b191750a1e07d418d80d710522b021a5cb07043b035c1ec41d39b361e5c3b1862b01ee0d2c1d681d304390eb64c586e1036245d456b434b80f646dc5d880f9093a2f9a0e9c49d03a50bd62c781a925dd0bbe03d91b6843b25ec0ebc6e1036245d4565417b81ee01ec8db817b03ae4c944bd41d7a64a03e4250887882f72ec48c9817a83a7163c94341a98dc22b320bdc5f90c5646dc1b34163a64a21b407c4117863e29fa07bc0f7155903ee8f4836681ef01ec3058cdf01f6045c5528a691b361e5c3b1909322ea00c43bc8c890f3e1bc43ca873d20c217e499f83151526254424c81a908ae2a14256871d095616c42ce85a1096e05ec07b83ad0859045e07d8d9b0f2e1d143b1866314d2045c552933f14b6116c9de8a85197e129437f8a8c822f17e42a48a7a81f701ec54e40b180f6075c05880fb176a0beca149325129103ee55680b183ae0bec07d81172556074c03d816305f64aac10e80b11279087617d92ab0dc227620b1c2fb255627d40b181d3926a1b844e8416385f64aac4a292ab1b361e5c3b186e1036207d428780d7063620a44e7411783ae271c08b8a6902c61264549416385f6366c0b18796822f075c07d8a6912a2271c17d8d9b0f2e1d8c3cc85eb264e296c22d8cbf1ac103ee17d8d9b0f2e18ac0eb807b022e4aac07d88b103a503ee17d92ab13ea03ea0b1c62b2505045e10e82fb02c6366c3cb8763022d087617d85f9137e15244e041d780f6317c03d8a25153a01ec17d8d9b0f2e1b944d4936f15f9058e458862b1b361e5c0b181d3255625420e9c935125e24dc24e928682c725dc4c3849d256d045e6fb8a7b063e29a207dd32501f2270424e89be8163126495b407b8106295c03d4095859a465203dc083039e020c03d809509e6182c15c80b108624b7c20885df0bce130c32381168163020c04a860b00f60ae495984f305f617ac30987970f321b940588ab501f6130c3208647022e179c141841501ae0a446b041178c1213cc61c942d07e2075c5ab82af181e03fa058c07b01060bec30987a10dfa1e5c37280950c1213cc1f691030506105406b829112a202c45568a431e7a293a058c7970dca501a04ac083039e01ec305808305f64acc1e286130f2a41843cb87330dca13cc2fa827b057202544b48633022e02c42fc84c30c8e0c1c2348fb926ce27a40b1846d2665058e4ef849d1492386c5584147893a113418c81d2812b4acc10e809481632fcc24e8a6912fe2b449b789fc812b184c3cb873311ae101a041c163012a0b340a38082812b02546d380b084bb06b47a240b1812a0bec30987970f320bd405841479aaa285207dc5eb25ce2b9c54589f126de25ca04ac16300f6182c041809508b620a46ce80e901ce0ae42f180fb0986191c32782ef028e09749b4807d1e290bbe8a684e2812b01ec041816305de025450a42ef81060bec2f586830c1e1e743cc86b519de0bbc34192b316120d9c1f68c7b01ae1a0c307879520c21e5c3bc868f0696307c58693dd15590d2e4fb834a8d1f304c58093dd15450d2e552921716090bbe959868f0d4a37845b58bfb186647bc61b4083a686058c03d85f50c1620ec2cb82cd01f617942eb84f7025e0ae4177808322a203f41a5412f825e44ca41dc07b05f64144341883b16124acc973849d1c3629a241dd2b326651a965c98bc117722d648f78bb68d1f30f45e0933b1bc116e6566849315dd0ece1d984e68a7b4b5c63d4413857240220d0c0392641058e0d082fb0bd616e4218868f0d06183c3cb8163197e2ad41b389030a79058e218807b0c16161c26185e308260ae40b1468f8b7210c40d082fb0d061a3c65f8ab522f20d9a347c5870d1e4df46ce468fa536162c624844116f516e60d082fb0c261e5c2dc86a50d1e01ec30585872566130c15c8d3d278d1a960d085b900f60bec309879f0de21a0c352883b0c5a442a41dcaa5122240bc61680d718f62ad2352c58b24162d246248ce9223e312a347c83b177916e617d81a10b72116c6ce8cbf0bc61a0c55a80fb256623622dcc5b9178216e40d082fb0c261e5c3bc879520c21a3c87e917917722edc9f8905f24b51a3e2dc8c61177213c42ce8c490d1e2d622dcc2fb0c261e5c2f585b918d6510449645b98d06182c17d86130f3a1ad42dc90fd094224948bd88fd23de24822dcc587245914f65cc88d485df0ae417942e1898a03349ad41d38bd6074c3cb860d0b6a16e20e9c73303a5068617d85eb0d06183c3cb879d0f2a1ad483081a105de2ae429e82e111da222c44d8b1a85df068434182fb0c1e1e5c21b911905c2127424f88d283430bec17781a08a7b238c5c094411799))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c09e818b11cd0d6e0c184b903b63682139c52303be26ba045c35b0f5e18741ea91c301162e1464f804d009608e409e8a1b011e0234050801500260764929864f059a44940fd89ed14c243fc07f8f210ca614040c181dd04e61e0a045c35b0c2e18741ea91c308c2117c4b9864f059a0b2c50080450116023c4b0922727f61db49b2801f28a525868e1813d19b627846e0896093c3146c4f04a0185960b3432791c3006e00d428d813d19b627864a5865291971e141c5868710d31a5c19b45019cea0404762435b87aa470c1ad8a1710d10d6e30383d5238602dc280851d1e820d6c64f450187aa022c8e180b7011a023c866861911961594280814112e64e942084973828a050406293fa8a030b3428081bd119a252e4e1817d0f8f1f1c4a58a4b035a2782466cf691ece38047b28b191ed5232e8e18c9f10d325cc4f947839f9e3e9480d8fbb0f050f56500865f10d200dc11c804508c20f52434ca012386281c30e86170f5e118464f804d0096023c0468015002640c40ec80ff1e420ad42f294550a3234bc46588690a962332503ca010cbe281c303851c940f25fc5004a039ed6041c7344a01856e27c24ffce751d2a3a5c74f81dd1d6d194e73481011d7d029e7b48f3f1ece380475f8f651e7635d405343238e22405c809901f06460c1432949fda056041c74e49f393e604040828e9a93e739440838ee093e347940b89267167527be324864704f605a48d4823493d318747eb81071e11277e500926f14e9275e9538cdc8bb7176c20a49d1a1f2150a4e7c2fb0bf20d9a3dec4330956125c1f0871d265e1ee43de87330de24c5c6b849c58cc62c424e0c5f1230926fe1c59087019d269e0768e5a93374d6467d41af819e1c5c89087b3035e366219bc33b066d26665028269164d265e5e98d28845308a413d4987932626165078b2c930702748c7497f81aa4ff24bcc04d016e139a4bbc607256125ce66d813c81074644041496f86b210424aacf9907563e8239fc2fb0e7d253e7468e8906763a2a0c4c041031125262af8474873b26a41348a24848713dc4988d9c83130624121839c8aa70b342a9493d878e145249dc45f219924d62cb83bc926748bc01281b92841231e16493ef03e2281c16f88c689ef165c27b81b7098524c62f191e3165d24a63198ee69243181c32f847491b3181c46c491189e21c62481c3ed120524362fe85fb1805240e31985f725164b1247dcab316910b7616e841491db17bc2f88a748e4f32fc218872691c7031401248e1989e125c5f848db96d23e0a46cc65f2391235e46b89850922266246bc48f130523560d8924891a73354861893e918f01bc04f48c58956180466c875c91874c8c54948bf9676125c59348b784d2271a459c8b312622512459c1af03662542157d15121d64394157809901fd22c62f38410915b16444a248ab8c0e17cc88682aa9153000c61f820b1cf5226e315924e912f378c85880fe912b066c9cb48918c8e193c180488d982a4302445cc4f09322efa443c31d14b922062f6849d1bb50a4e0d982850bda0a4c69048738c564e82438d0fb0e3921b653181b313de2b7c4ff486b989e2e845be483b87da41623edc5ed12751f2e71589a68f8f13fc49947a7a3f62a923b0d43d06451bfe1fa8a79274d1b86878818f0d5302dc1cc46a580e22d4a03ac07519fd0ab69c08a7905591a3e2088b63082d19ee37288a1095916f61e890dc8b6f457c0029189010916c605b90dc8a9317548fa450fa4ee29ea282c0c3263112de01191f6895b2c1c53382c288db0d4c208442d9146127c53d44078b22271a177c873093621c2130c261091e125448942619852126c48441f5863a2dca0d0ccd70fb61d82069c07b01a62ec4069807b232607d417d82ef204206820fac0d300f6316a0d0c2fb05de03e4069807b1821058e3cb87a10dca228437e874e822f06841de40978962025a069c11701a629b417d88e115a20a145cb80df22f9045e0b180d305f602c403d91b701f2366c3d086fd0f2e228437287950bf207d424a8261022e1d3c4cd8ac683eb236c44a81f5115509865248ab1031b037c90b416382c62c6c0b180d305f609844708407264a0634072896e880f16245c38da31721098652e8aa50c5a1624130416381a60bec203863b02c6225a203cd9b0f2e1ccc37280f90b122a945c3824711b509863548a5e848f039414a8505222d045e51e816f149903ee5ff8d0681ef0a1c36540d381f6163c17d80b101a6045c07b9429254e12840d5840704c2091c92b8d06848f0bec49487cb0bf242dc1698a4d11f645dc39f867b029e12cc1238a70880f266c5064117816203ec06982fb022e12848dc88bf115217e41308d06822f2c242c782fb01f22cc41b340d38b1e0bec08b932501ee50a4250849d11da2c6c45687c50f8e17e485b82d3149a07b48bb873f0cf6053c06941178b1e22dc07c8abf11862ca45a5929d1b2e4eea07dc2fb0b1e101c08b80fb1336221a130c4a106360984947890327b6485a130c28504c223145018e65105109861f68cbf18f6367421880d727ba231a07bc58f264a0bec07c818d01ae098463d8ab501ed09862c782fb04c20c7c07c898e81f718c407c80fa822f163c44b80f9022e0982203c89127da291a130c5eb04c216dc2da8d4483af075c54e418d831a16d42e0917c87b3) (ReplayFast.packedGroup 6 0x60c1c5802a83073ea481282a3020a3b7a099d0171f4a04141518eda805700ac034868701961a5c283901681b70d6c84040cf9f4e407c15181051db9032e3428711220a0c1406783250a3e16ca00cc0a70152470c00c90191c7e032c50b80b7204e371406d8f6f00d21a1c434902281b7470c00c80cb142e02dc6e29027193e0ce471f9019014e02a46e08faf008208f48118035005a0c141cf875b1dfe03149fd80eb07f204a419a40cb803240648e18e3f005a029c05189fd1e421ebc15190271b8a3ebc020823d19b6408c1378efe8033032c05380a90146470c0f081df0032060c6e08fa5097239d470681331f4e1ebc46580da83073cdc15186528033028c04582b9014e032c0f081df142e02dc06d8035193e0bec42782650116470c0c1801921160b2c3238c4f12e6133c49e91070a8e3eb47b681d51901060e07580ed125603246ce8171189d036e7b48dc11f51032e045818301b61ebc065902681b7029c13280a301160c8c05b8045142e00dc06d89fd14060bec28189ab0a36423415c432383060c8c81281050eda3b7a0c1c08b01960f548e183bf0116029c0658dc504ca0cc44bd91c30eea148c17e40cb85f626da053c0cb0146022c0538cc1016a013c4f9804d008a0a8c19c84b91406036c0c1832306ae27f417d81dd0a0626ac855906312a626342d680e313fd0c8e81281071d31060e06d80a313e60a8c25c8a030306010401391c30646000c74b8b191d350c8e1df81071c7a01441c583230d0a339a06dd017020e3a52053c0cb014e3f5c083876d1d01032e8e187af01b60ce41ac80cb009e37047ea8e271f9e3f6c7e88f9101560e7c29289bf019e05c49c487168197036c1ac80a30f5e470c0658f6f1ed238047a38f671eca33041c586531cd2339c15186851e6e441429280ce81b72e1464f804d00963a040468013020203fc76440cb81461ebc04583590196409c80a901d1faa0bec2818cc11d32040476f82a31f52077429289ab215626c2065c3590672028c3d791c30156036c17d80cb0663028c04582b881b740648118fdb1c7e371401883051982014474e8f210266339c15183350d023ebc06d8d1c819702ac1ac83390f5e022c8e180cb28421dd4198852305fa330428084fa8a47191c1cc45018f5e022c8e18a1b0a02140c54f89ab123a06b40b88a2719fe3112198c37b2032408c7ed8e3f060a330474e8a1b0266247c1fc8334819702ac1ac83390f5e022c8e180cb2032408c7ed8e3f1b8a0c146608a6b1d3a038c06f833481970d6404591c30662191c32782fd19820514065800309f6465c48f40cb81161404065838b223a4bf446f45018146022c74a861702660a8c43d81dd1f490cc61ac80a30116470c28d833089f7028c04591c31c6e000c28181011356379c0ee835b85463832198c3310196389c64a8c930f450cc67e78d6f1ada1e8a065c50307162eca053cfd7020a3b22051d1c31c62028c06587af1fca3f841c580a71d0e339c3438697066e3f8a053c7af1fca470c7188fe10716327c01a833906b201147f58fe3011e0e7c18283370e5e4414388833110c2147ca0e90e51ea9022e04580a701970d6c7f381070eda3a1a053c08b09f602dc7f291c3014e02d49c58e311eaa3f843d9838b0d0a1c440658c9f06b23fac7f1830510c1032e04584fb238602d40f8808d0eaa03fc00980cb009604f423089f089f7022c8e18e31014e3d5402280351fc23a1c0838fe70f5e44547f28feb1fc60c14a0040a78116470c02780371b8208e40228339016e029c2a28723220e3f947e18e311f2a3fa402885b086b73b347f340a7806e011405b808b2386029c7f38e311fca3f8458c8fe2814f34047f5408b81160d6c05343d5a056041c0828e9d0eda3b921adc2390ac63704302853f09f63202053d1c306b60f543d78501014e2e1464f804b0026009c2918f691c023d1c7b2865300a20d24151914d1e6e3db42d8c041047a1e3a291c5031f9e3a5471b86170416078409982a30cd208f47d240a78a020adc045835b0a8a0f5485587af0a3e470c995845f0f06285c66080ed0eda4fec04780c528461bfc2d8822d014e148c4fa8b0910da239c497893724be24e23c1c7831ed238047b28f671cd20e2c067881b19cd1e0e28186170546336c7d2813d03ba219a280c2b701160d6c2a283d521561ebc28f91c30f064cac45e896112c607744738cc1027a336c48c850092c73da47008f651b323d9a473c1e111ce3f3a4b0c96302fa267a473c1e11faa389c0d78fd08f070adc045835b0a8a0f5485587af0c0a2e143c1903116da05f458a47838096004c026808d193e151477480ff0ca640c44b58b5f14b207840718e808c2f3b6c0808e948a4735d47dd8fbf1f7a4b8470a43d586b6213c2a2808b0c0a470c28e86490cbe19844f88f41006a0f540ea923d12e50f561ad85450116181428e86492386197c33089f11e82285c048808f0282031401a884f0b5e44da1adc08b0a3e470c1ea85630c3a327c02689f3016a0a8c25c8523020e27a471e835b1ed5148e0018e8106b639a225ccfab020e39d21eac08b0a3e470c71f8f6f07aa3f6c105835b1f5e148c25c90228a4740ac08282a31dc912e68e18e3f0f5e409c63f901887ab470c71f808b198202d47908e9d009a011408381332656004c81587af229a117c813902d19b6)) (q (ReplayFast.packedGroup 6 0x19e050808d19ce019c366811280d301a405b8f9d1f42133c78240699f423e640578e0b1e0a014402180b71f3a04743c780a3016e3e741d080b51f1e08ec7c6815f0e5a448405b8f9d025a01a42d38f3481473e8c05180b51f1d028e0288043016e3e741d0811d014209041e4872b0e121dcc0ac80a282bf047405b86d71f3904b61c58f96822739cc0898f9a823b02dc7ce8f9906763e5a089c129025a3bbc062919a81473bbc66d8ec2812732f465d8650810b230c96591570126044c04280a3117d044e183815f02260bec04282030c6e18ec111811d0f9617e44a6942926a229dc4ef42238446057e127815f258e1654370424f8ab6057e0af91568447044c1b194251185057e965878d022602140af8c470a9e366c3cb86e526de230a0afc78d2076044c24b90f510c62f3a089c8c30226238465892a90c6617d4165866106c20c1a089c36319624aa416586330226332c470411391c202140d992cb050a024c0f5811305a21e1a089c11304ca0adc0af411d92b2125c4ab4113850a02140d981130e3502e638d8d930da1024e5f68497189502162878085017232c418393070b620b1c4a0408599621454183930700ee166404985d10aa601dc2cc82cb04ee09d484c8c67023602141b5943e8127024c65885150c660c1c98380770b3216c416585b30446178c2f285d7049e065c156906504ea503c042811d217221d427e42239962145498383070b3201dc31985b30126088c2d8850f0a4a027404d836b07960d6c30493388a4b32c428a9307060e166403b86330a4a16ce3d185528a4b024c2cc82cb2132231c08d93c08a1f4c1c183851512524aa20a1c14303ce2752163c63b0a1e4c9446b425b960e1b8c8958285059a2dc40f382c7021a426208ac28505a618dc31d86390bfe16742788d1704b61ee4450916327360f7c08a4515a60e0c1c65882cd117e4b2c28a849718a216b45494515859a29ec2d68bf286c72f9c24b8c428447088c12a85b68447377c2d390648247181428e406f8bba165c28a859700de1494111812280df177495a86430b62165c0378ceb046901be2cb81230bba4ad4037804482470d8c1cc4085810a048c24345b18b6616c41b191688bab485450545b3859a01dc27b89348a4b177c2ea85dd0bc214922d8c5b100be4f0a2d8d1bb059a24cc67180c521310ba667180d7160e1b8c372912b0e060ba43c445ad85a601dc2d687030dca2284583921f058516b667082652132377c08687528ad717bc34843cb87960212206c6c9081914fe2f88d308a4b17d426186410bd1144687f804c8a0f265c6ec45018886434a23ec3e3092246043cb87330e8a11f463a44fb895648dc38e44b995f642ba231c5ed11d9111e4548db487ab2bd498543ad88de12f21adc44708c615aa002c00522610cd60de8d2506630cc4a0a41bba17206ea198c33128264a644e443319356504c513426d8c0a4b4208cc11916fa0bec5bf811916fa09b452d811916fa366c3cb86e50662069c3108ac28663296c08c8b7d0bf201ec561921701ae464470d8b60864b4ae403d43238c7a49e41b3419f833e2c1a17fc1a724d90a6e1f384b107590a4e30289488233296c561811916de0a4c5b080e305350a9e0be935685374f7c5b3429396fe0a4c4f5828502322dbc303829b162e0adc7758545054e2dd43458b7a854f2d9c255852d16f225b496686e320c249ec5bd429385260b34352804a853705f41378b6685270a1408c8b6f1dc6233c24d817101be4ee45838b6b0dd61abc378829320da2dd2149c3ed0c66233c2cb92310e4e2c5a137d3d905f104665b3811916c2502c137411994b6038c14282910dd61b24371912b16fe197c2f984391ab2180472b8943093a233c5b58b590c6641fc4f5829b162e0b2c08c8b7b16220b441498b7485370a149af81eb16f509be58b8b7f14b60a142f8896d0c0e3ba42a2845d16ce197c16993791eba27ac46782cd16f609bc5b580950f6a2dd2137c3e7096241ec5ac906b082109b65bf85f916ea296c78690a8848f1ccc37291ed093e091a0d0c59d0b1206820c1c1a7016104ce06f81712771036e2c681eb21c62c1a051c2690145033e0d38d8881970bec95540a785f603e2051c1ad0e360bfc9b7408b873a2d0a023ca1904d22672015c6fd0dda1be43a740298c0e0ae2013c4ab0ab900668e180a3014e006401580cf008e0d6488a804b011a004c06d8101004e03fc6f340278032470c05180a70056033c02383590096004c88a808d01fe028c05380190056033c8e1804706b2012c06d8101004e035404586170ca63b7476f80290716032a06dc0192386028c053802b019e011c1ac804b004e035404580031cd23a5474c820b07161ecc74b80cb8676032a023c9f314060a8c25c823d03b6462c35c8d1922421b6c0238e3d020e000a067c02b0032035405191c3006e340402289f3011a0244153887f019e17442f18de2819f00ac00c8d012386035401b8045012221fc05189f3054e0a6c04680ff003e20342f48511238100ae00c80d50146022c8e18c9f006a285c1ac808f005623346e082b90eda4594880801f11764704164851304024c0a015c019193e0d6405391c3005608f40ed918b0d72346489086db008e1db484040478152082c023816f04d900ae00c83590672035405380a30116470c06780db0266) (ReplayFast.packedGroup 6 0x11143a5895c85eb41ec4d940958666259421a898b012a25144a880e3137226cc4ae8285160e0b4c17a86e2860725743a582d303d64e7c252938d021a0c0c245409588fa0b3421a898b0666259432f89511366038c04a89a921c20c7c4bd895d0b5a26e218fc0e3093a0c7c2b540958c5a16c404a93e912d2143a286c45d082111f619982b8886b0ccc21a82b888e31a2c4d944358c0e3ba422e897e866710d423889b70a1a10c44a8833313161f4c17d860d0f2e22844ae8aeb12ce035c0d380b12322050c23e450d88e226dc4a8833313160bec4c984450fa6105c06b8aeb12b911c6866845d13160ccc4a8443588e2133a199c9930a620ccc4db85150cc60b2c292897b1be2046421a80e308ae12444ce863312522c444a2850d13510cce1fc90b50666483443c433387f242d43e989930a2a26d433182cb13660bec30687970ec61de44dc80f91bd212444bd899d0c662c444d4833317aa2512298c879093e115a292c49d08ad0c6618c811888af115c4ae4515a1c214546ff85588a2b26cc2ac806f27d1143e85d828512b913f64ae887902de488c4dc420d8936082c1068138899f26dc43c895101be0bec4dc921712b904d606f849b026911f645989a888e321e4a05898b12ba254424f84579ab2264a202c55f21550c8e2f5832287e316245ea43e385f6366a0e9c08503a62f7a1e5ccbf254a31ea1d0cd7d13710e6e87886a900990e5e746861d1d550e1e0d8826906662e2a1b6cbdf010a0f621b2cc6f05a62d321b1d1d308150af615e889286c3272433689da86b712648e6434b8d764122091c55f02450cde414845b007a3aea183c3cf058f470c1cc42c58bb2179c1f882ae855b00f43d242898bfe180c61042558b26199a124c9db14720b4c4f242318e4a26b451481ad1541085e3329430838f17c41cd4187a61651341e34173923e45ca068d0f112e5029e0538a7b02d62a34248862f155a03445528d11139d03460688aad05f6366c3ca906102d62a349648a8481a32ab417d8d9b0f2e1ccc55280d10b2e17e452180a714f605ac54684910f4e395452d844d22de0c6453485b102e615c41184173955a17e4521816b151a029c53d88a3021e248c3a3879905f6183a0b5c16b14aa0bec0538a7b14d212740e3416b814e29ec9088aad02d62a4c05382fb0c26061c451842d0f3e1bc40b891eb150905ae55280a714860bec3098797030e228c21682171a221ccc45080d10b2a18cc23785f514f61fd43fb84c9213e293c5568d8d0e962934169859f0b4215cc0b9816b058a428c2024217954a18b48b04187950a290c55280d10b62271c0f5824f05f6184c3cb877911421b3c31685950c6617d40538a7b0bfa0924549854d149e085c1ae8186842f160c2e2935f1559061e2d889c70b2a0e5c0308743042d03460538a7b0bd61fd43fb8a9d150a10dc1f085fd23021e5c3ca87630e661de40688a6905f60ab423782c7154a361c12a862d09da45d45ea8321062e196c4e38187148607ac841828906ca160a163ca85014e29ec21b91810f2e1ccc72b88a2855b2a7454280a714f610dc8c087970e6603445348a8d173a18bc2489283138e11f40c2427785a6290a0e3c0f91559029e556862b014e29a40e38a93093229544e74255954a086617d8d06838f460c05381c7151a086403d928b197e116c0254219953a0bec10c8a4f0c261e5c3b188a1155a071c54683ed014e29a412a85c514861d2c84b939084ab423c6ce811884330bec54e80a703ae02c40d389d6838f2ab40538a690926295487e40a7814e071c6c382191559029e0e38d87014d071e12a8aad049e071a12ac25523060ab212ac277154a16542fb8633014e344484f8254855b1f4c17d82ad22221832156d27d151a02cc06b85951146225491a8061026e043c521427791462a14549845705f617f4306879f0de224fc5564255949e2ab44518a850a62290a053caad04aa2a4c13b80a721fa49f422d8c9f18f509de05390fd197e49f2053c25d24fa029a12ec431197d0956451849b08ae43f210cc2fb1b361e5c3bc8763154a071c54e917517aa22ca0e3c2fb1b361e7435a86c70bf22a943fc85950b620f1c95c81a70432138452d8a8523de2a8c4a881e303ca071c13288b7149e198c165908b0a920b4483342198ff20f1c95c81a70b62271c2fb82fb1b361e5483087970ef21b3c5528a93148603e40f5848f04322a34030863307da4a2c1b689f726e62a8a127caa51b0e16c46884223916e2542075c039018a04ec075417b81fe45920afc3e317b5050e166807702862dc20acc573025b0b4c39f412b837a04ac5128a9d05720562095c15f025a22cc09589c7255a4a9a095c12d02be05ec45981bd04f6088c52788b70255088e096815f285105ee0bd895082bf0bec096415984f6022c12e89a8825b09ec6bc81bd066204ae15c8f44823b0d2c6e48f30822741047268387209d03d60478255152102be86c84bc815711bc1bc40a387820462050c0f5005a0e2c3b0406780ce3c12034c69b0215019e03380691d86040450b8e7280d3336c03380a11ce6041c7cf879b1f2e3bbc739812b229a3e84051833906aa3e744aa80ab099e01a48e18e0a8147019c02640a180ce285a034c38b14821e12033c069016e3e740508f99015e382c7828f97071600b419b872d23564484033846f08e1))) (q (q (ReplayFast.packedGroup 6 0x212464488468c23209417b90850bbe1052306c4971ab22022301c85d0c1a014c02a88510f9e204442c849b0fee28b42c6858b0c061f9a306c6610be60b2ca0f885110220bdc3fb8499156e20ac37a85950d76443a301c929105517f60be8c8c8a63182c17d942908f90b7e16f88c8845f14c45494111a0223b6471a8fcd1e323fc46a19005007e052c120811083ff07fc11745fba29608da2eed2890381140e7878f190a063c022ebc8b3144913f627e8a928bab18f485d86ed050a0a544af81ad13b5171692c92f88b6f48a483985b125a516ce6a783008b4f198c3eb4593882e00d434745838b2a0e6a2b8c0ed0ab3470c4b9455381da33ec45d91c100de41fa2a7c1ad036228922a4d1c321de4e940a0444f889e04621cac1b10a960e52296c54b2389115e72c8e71020a393a222cc9f082d10f60a98e9087c706c493143c586e65012130c43f070109760148ee884a718fc1e284e281f7369c9848431268603ec13c81a705f6182c6cd87970dca33bc41480d7052a11f207dc0fb088a303207dc0fb088a306207dc5890c5a03ec10cc2fb0fa60d9a07dd34304ba09841f18219092603ec218863b088a2e44276841701ae297c129897084c303ec21e826087c703ec13083e3087b138467743e38432124c07d843105f60f8c13c8417034e035c21e82950dda1e846cd8b970c1d10f62228a5e87c708642498bb08433098407d83e30432138422b82fb17fe183c3cb87790ec618ec2968bd5087a279a10cc45705f62ffc07d852d0432183c3cb876322ea00c42f584310f2a49d42768779088a2a045c6883728521e44143838525f514b62228bf888af03ec17d8457088a2fda22bcbff0c1e1e5c372843104f2069c20b80d7052a111454040fba692124c2488b8901f609843058bc90cf210de2ca830681f74d1417d84370802124407d443792d213b41f1863b05f610dc5e785fd0c1e41c43cb81a70ef213ba21bc2fb140a50a405343e3888a0f8c21b849517f510de21b8899284a21ba21bc3e3086210dc296854911ea23e424984571655152629684a1092a2e3422b8bf68a5b47f45e2443787c610c421b852d092a2f5c24a917908ae30ba296c8ef22f2115c48d43e399de10c465f852d086e2fcc296854917c610dc5f683e317924b1c5f543e385f6167427885fd07c645ac3ce841924c9152631d90b5264a05aa296c431197e23f424f8bce84c314b41308431197e0212296c085086232fc3058b69010a14b421882fb088a2fd4249920121ae105c5e380d71526282457b9429050a45b48be92c7121914c65838af68a5b10c4305848f197e1a2203cc89500f1149696787708a2b3d347c981dd225d13f63108af6899f10ec43944718c0a4ca222bc0b316ba00f4347443da85e033a005c00b019d10360d882950396103437541d18be207440cc863d04ca069c37c8fb5045d0bd62c489ce84f32d7403d41718b1e126418441158ec606c48ad40cf92a2257406780d70606268c58386e320c204544db81710cc225944dc82f9132505c64a880cf01ae257418189a302e2262c9ef899282e304544db8951019e035c4ae8b070dda0a14318899302e20f3439b85cd13520f7c13c89ae82e3327c067411592ba033c06b89510606268c17d843d1b61033e22b89510606268c08a897b019e26dc17a899d1916117c08c83d7078211c443c817101be397a238c0cf136e115c17a899d132618cc08a895d0606268c238896502fa09bc4dc447186064cdc4a885f1134611c44dc42f593260f9c18189a3094e04544bd89510be20bd2245c17d04dd11c633082cb056e23142c3943125d9033e08a895d08e20c0c99b895105f618c4973861325de1e5c067807a822b257422b8951022a26dc17d84710c261e5c37288a10c42069c8c889a91166050c26744718606260208ac45712a2257414283031346264c08a81a7051e1b8c830847112ca0be44dc4471856e122c0de852d058a105208ac45712a225741428303232226a408a91430a8a122c238894489170adc7738929097a054c6b4411588ae46444d4895112ca122c671811510f1122e18189a308ae25444ae88ad116606642478c7b1339115e18180851316115c4a840a186760282179c6330ba90a262eb82f282a317ec14440c182a2030223ec0a715551166413808488a3321c49542b1a61a0ac221ac0352361102e9d892e2866718ac33f42f38b9e0bca18fc88317d10c0e4a8809510f20ccc4b2811581be13f204ac95d012a1cec376831f131611645838950812b0c0c4db8095066625944dc831f131625dc230811913260f8421884591ae235cc20590a7133a0c744bd89a9258226bc4ae8951022a26ca181c095063e262c4dc845907c61e5c3998611133a0c0c08c863305f6262c228860b132611a424590a71ac64024747860912f615bc279899b24d90c0e4dc833312ca0c7c4c584590c2226741f187970ef21ccc4508451132610d44bd83cf1ae218ec8b489b30606251222cc0e312a110d68658950863f0c7c08c8435136e26e4199896508b22ccc3ca906108fa26744c990d512b911f604a833312a210d44db82fb063e046422c848b08fa04ac287c2cd24a5122e4c98119135e15b47fc447d87da18cc17d84f318720c94141915c863f10d44db845b063e32fc4ce4435812a236218fc993137212c419989651372) (ReplayFast.packedGroup 6 0x49a22c2c56527d5078e89481e28a6b0f1c192452f8c5e1e4a1b4d0bb0b8e0da2185c3ef0615073e297896726224b9a039c1cf0b2a13cc05380530f2e1b94039920f0c4101ce0e780730b62276429a8095014d14d6053806d17ba2b62147c9d90b1a2c120e7c0a700a61e5c37281cf00f6069c3108acc839f029c02987970dca01ec0d3862100da073c3998ad915c2429c08c407380da029c02987970dca0a3c03d81a700e501be0378dfe869b0614583428f8b2a13cc907806d014e014c3cb86e500e718843b3406d814e13cc30480530f2e1b9419281a700da01cc14782950506035c88180b300a61e5c37281a70c420bec988858480e7029c02987970dca13cc19281a70c4201b403982fb289a4e3c40788010f8603ec84e407389e60c940db806d034e029c02987970dca24c403986290c6601bc02987970dca18845068a2303770bec191406d839e01b42798325036e029c02987970dca069c31086090f3a1b1c17d8813126201cc0dd826503ca033a0ddc2cd0b2e13cc8788d6b046614d400091870a8501ce27985f50c12183c2f4406d8c2251340e780a700a61e5c37284f3064a069c304860b0c22439c48188bb0c1e01cc012882103aa1654304890321ce48d403684f30bea10542ef89d1215a0d341da83db0a9a06ea308c0fb014e014c3cb86e509e60c940d386210c124c4430885b90d291846881860f8bce0a0c9284585941a1612306c2390985180e029879705f617ac33780f915e516d69b4887e8377354405982b900e64dfa09fc2cb0a9a04fc35e81ba8b0b0c8c2da85c10db1114e2298bde80a3014469d424580a209122bfc051283115860288884801f0144007453380a2189a28bc0510c4914060288692897701448a2448580a243da241cbbb13f607ac56741cf839e13cc2b08533274d120630493a7228214e21a2c59700de0d12140c2810636221a23fd10918f511ee14986470a2d106e30e897e808f011c59a43c5852a18ec37486b304410e3e5478bfd15e235645ec43418c1e1e5c3728341052a4bdc1c743418c1e1e5c3728621115e0d04569438f85f6183c3cb86e50c4222bc57691db158d0d06072829517fe34ca19ec07b00e6241c192430f81c64822159ce13056608247a241c3838633ea186c34102310bde19e811885e70bec48f425f8bf6333212cd1c305922e1411c8891046d089e87388bb078908966ab82948443152c92a414381ae050a109c0d71381018e53588a500c627220bfc0ed066e08e20b0d2030afd0146028805310221e5c4508ab7014e014209ac0ed0bee5042029c2fb01f6184a028c135102e014402987e680a301443fb8095835a033a02bc6ef19c101463fb805100ab09a4067405180ae014402a82130da242cc06f829480a7014c42f4057812a1f3a029c859026a015c0b0805300aa1fac63c87ec82c3015c55b881080af015c02a86f50d7632242c288570fee2044429885d00a601542cb8517034e47ca04ac09510b9049e22d923c812b04d404a8126826f038c5ef412780a60154093885f102e204465286011081049e428885f0956210208dc33b0231025609a805300ae015404a82cd024e488408d822702c23bd409d8e7d1e0e04dc0838fc0826f049c166865f026d058609385f30cbe41fc0bf931502c105fe2f9865f024e41fc1669221044e377402980550d1a05841868485097603fc75c8ef300aa014c77890f1265611846ce88570b523bdc77c841d206e148441e8823107e100c1fd825e82c3197c27184e508c20e3a08dc5f30cbe049c83f8ddd00a2015408d86ab1a8e2f840b084851c42336c6f28423108105866a38be10cbe014402a93152626385c70e84df0676118440f881c82370b34093865f023604de22e81368237197c271805100ae046c24082cd024e48841128e03044238a4101865f04b238ec240816100a2015c0bf8e0f0766139c05b93e282ff1324094805700a2076c0bf8df884b317cc24182590c0e47c208dc2cd028217cc32f812720fe377453c82f30236121435f8b1d19b6138c272845d076201441b9830f2486215c17b8841083633f46f5441b80a2106c2118e451c82392471c8461206e309432a831d10a90bde7088e4b0a4e391a179d215245627b2093c05700a2015431989cd024e323c1798c98824f273435e863300ee049c9c08201000202741ba4127939a049c02b8055198e35243a88bd11a9902563fb847b05ee025402980570fc21f7455b86110dee035c3698caf0fc611fc3f440959022014c02a91f3035a025223dc7f701c6184440842f780a601543ef880323e606b43ec42f3a4560bca09bc5f3244241fc17b8831093a20aa09ac13510ba433422e88310fee43342188461026e117407186110f820b2c0684137893e04dc35690b30e6a11ec072912c88f7395c3f74137893e014c02880e1026d04d6428860310ba183430b87f700ae014c09a8b1308f6210a09ac0530e8e1d3438786b10df204d455b865310ae199c40383e7094e14043ff4667a19a117c40146538ca6158c8a146538f8218e616592528c2f123c17b805300ae015449187490d76185c5528c890ffa1fcc2c2918d10ad185e02b805312461d1c39a91388c1b183441c461198e22ada306c7f10cc2014c02a860d105e202455b91f30de61bd437b81a721661aec3578b07026a035c3e486112322)) (q (ReplayFast.packedGroup 6 0x11c50c85b118522e7c1e08499187a17c42678bfa808f30f410182e5008e033c0d68d9115dd01e607e847d001201e416682031876055402987970ef2228437287630f2a0bec2f58c3d156a17e459a884d186e30bc2c492a709da424c0da82f507e22e7c4b492250c520c541c280f70cb5049e57d812682ab30ec0aa80530f2e1d8c17d81570162069c8ba8c3682af01e461d815500a61e5c3bc876305f600241f88c3682ab30bc07ec0fd00f330ec61e82fb1b361e5c3728079151903f661d8a8d001216c403d81a7187a0bec9a88aee8197410c12d4093863a046203ac5650c0e4faa004c909151a037c61e8009166a05bc9118aee80a30bec13c942b232100265468075001230ec02987970ce6024c0288b550c25024e5468075001230ec61e8a19019630ba03cca19019e4dbc5774075812601e403a8009187630f417d8ae9031a2412049c079001230ec61e85f90c56014c3ca879712122bbc61b824709da1e445eb40798012029c61d4075801230ec03a806f01a6069c61e85f905f60d0203acc2900ea13240a94075801230ec17d83dd121101460048c3b187a17e417d8341034e01e40694011861e1d5a004c00900a203b454682b7097a004421e4051921224ec08c8a8d001230a45818aee801337cc08c90cd08ba450c15b80ed02ea0022008c0df01c62392004c0d5129d00162fb80050be64932002c5f50be600142b780050012024c2fa85cf0b9617cc1ac85670a860a8c6b14005800a01440088d5b1b56055402880111b56024c2fa85cf0b9617cc6e090e8802317d42e7864d0c9600449ff80fd037900461aa80750126004203ad1c31a4a360c6d280051abe19343258399046e32741c5820b13f101462f985f708d217d42f98156801317d42f9800900a201d40abc6771b5501d667a80518672024c0048daf000a356c1208ccf0bea173c2e585f302ba0d5c6c58d7f1b3e02b42b3851f0a8601440ab807482bb00242f98dab0bea151c04980051ab636ac2e785cb0a7637040aacd23021f07840674009821e024c2fa85f302aa49c40ae800906724fd42648547012600146de8cd31abe36946c78d15007e052c12083c9015a0e7c34b85008013024c93885f50be604640048da51b1e0cec6c1415d816e13643d4415586b233d2087c10f0f5e05546678da91b56024c6d78d8b24e2062a0aac0d5021f17d42f9810f02ba055404985f50be6363c938854682bb362c087c093021e49c40ae8daf199e36a46d5818b88461484609415d8be617dc233864509c9043e2fa85f3021e05561ac856e821f191466784df1b52367c2118d0d180d024e2fa864d0c96024c01b81bd101a03f60ca9302812703f4049929481fb19342fb85710c96001432691c3046e024c2fa85f30cd1024e2fb859b01fa129404982fb22d6043c4534093812619342fb864b047203441cd80d281270bec0aa810f02ba32e407e84a50bee166c32686450c96024c8b5835709ce11220aac5f706b2055408780ec82ab1914325864d05f6024a07ec0fd021f17dc326855881fb043c07e815d02aa0d5c1aa818b03a636cc6d58d8f0832330a0e9c5f70be60bca0c5c5f50c9a19142f985f70c9632e4049831f0aaa0fda0aac10f0be617dc233810f0bee05540e982511b3e34340c58bde84a317dc2018d0917bd074e0ae85f70bea17cc65c8d09152633cc18f91f9089105566bf8d0902a905762fb80ec82ab17dc82e40fd821e17dc08c844d01fa46646bf85f7089a17d46cf8d0d06922f7c18e81d2821f191427287af09c503f605b84be81eb0d1c08c405d81c62fca02cc47d0a9e033a00dc4030802486a008c5f50b9e172c2f985390a8d00165c280050022017400d80591a9634da03acd77053a358a002c64d0bee156400285f701da061432285f30bee02d488a80d5183632e2002c0f5000a0bec68a807501fe004c85240f58bee001432686450c960bec07a80ed030a024a07ac2fb1a2a19342fb80f52632057403a40f585f6345407e80758d0a334a002c00502aa02d407a85f70c9a043c2b885f50be617dc5f88cdf01c619346538ca1020a32e413180450f5e25cc233817300ea32cc65a838b0d0d043e2f985f50bee2fc466f80e30c9a17440ae816501fa4c642448b0b01da09f44788ca3021e0e3a0aac5f30c9a19142fb864b1a2a1a14669815d01fa4c64076891f012500162f980b50bea05541988251013e00142a38680800b19142f985f724e20ed400292fe82ab02d419a8251013e17cc32285f70d1210c41d9815484a317cc12882750572174a344c0b5013e1ddc2fa86450be617dc6928d230a8e119c0029270866b02d407a427d8be624aa07ac5f50b9e172c2f9917f032209f419a80f50a8d1a1e2f98bbe8d0b1934322864b0202330404945d38b96174c8a943358bea17cc19a46818be616a42848dbc8cff06c4067467998b2167462f4669866232aa333c0e111a50e0e14286a684bb09741c14653a3c22a4a024d0f100920512314c2d30959189e2b6818688a70b342d641d39526074c487444d889a114a312d36f019d185e02987970e660bec2e292e70b7e49fc5f74613956a4b52308c79700a5104e52a862114450c962348412856702a42b040839c260acc6e38e2480f316542ad832500f2020a307c9c309f9171e4eb889e844f01cc2b6411f87da439c45d8227023e) (ReplayFast.packedGroup 6 0xbec95381a70ec613bc13a81191a0a06ac0da8313284a07d4319846f11421b943d0837b160e035c63d808502662c9c015800f160e037405e939b11e500ae0158834801f0214264800f0946058c4c74247814e086417d863b254e014c3cb94250c6e2284372825704de091c02987970dca029c5828b0701ae31ec0fa426f828609ba10cc27d0432306213ec05324961e5a10cc21900a61e5c39982750232479c22081f5014e18d429e8bee8433014c3cb821925e61624582421980a61e5c37280a70c4206c427f90e10a7d07d60fa80a700a61e5c372867f0c4107d6053828b036207d412b80530f2e09f455a828d12b6162410c428d80121254432428b85f6014c3cb876322ea2c1213ec59900ee09f49cb923484fb01dc166859901ae15040d383bd004648d20fac0530f2e1ccc13a8119001207d455a87790ec60bec12b8ad715b616241f892a3139d00ae01587c484f30a1c32d42479312091c43b427584ae003413a80a700a61e5c45086e502861de43b182fb07e209e42a080e315ad09e602987970ef20bec12b8275014e228437281430ec60fc41374275801a061405380530f2e19fc2a0426f8362256a131c2d705b628ea12dc66502f5095e29880530f2e1d8c17d88b322ea28ba128c4870011084686d8008841f11bc2488602841b425425d40ef8cc618e48e191a5275610d401a80ee827308341088138841b18ec10792050d5a1abc8598707052a0834176424b8be231f202bc057273504ce2cc813284672f0424e8c1f1ab22c320ffc08f002a07ea0fec5990735074e299871683a30024319817a839f01cc31341438c422c1c0d38142838b0034313413fa656304a002c005027d06fe0028552837700140ff41a5800a225a003c005000d068e00291a2832f00142a6418d800a19aa032c00500c9062e00282a482f7001483f4175800a4a820b5c00505190576002935882af00141454153800a1e8a099c005213d04760028cf0816300140cb4089800a1942036c0050bd100ee2f68704801b003401d806d023a04ac22f8592801b01b400683cd057202c2006c11d001a01b41e8812b288603a4022406d823a00341e7893b007602242088417197e01b4165854880db002406b81bd00da0bec0998231138616ac25483dc826712f40a980fb1f0101b625e806d001218bc0de8c2b0662092c4e08f81152610fc5434111853246fa01dc00d02660444945803b17960d4c12b413396ba0d4ca104111801a0f4402240b1a58e0034158835308220b145ae40898f5e00360068599058d00ce54388ff02662b8a006c005011218cc6a98cbf18f60fb42d284e10862003496383f3051612e458492ad07da31ec01982fb00a64b9c3cb86e50c1e126c2d583cb0b8d00ce6c2835d235e4ab406b833100662c2c14a85d50dd2223c493834b1e8500ce5528a9f154e2a5463b400d8162022427083ed18f6354c006859527061b7c85692b901d60dac1e391a119521312006c0890b4a151c2b3812b0162138463d8cbf23861dd401a90ef214a0114291883b0602023c17e81fd021a00cc168800d06620d82058c1bd23861b7a010c3cb02d5007600280170042007418888748113055c05884e123860e6436f83930b0e193c1ae808906f2008c00b81bf008a023c0fd91c307260de400b804521424e5c3b683ef12de429490e86df0902151c006811100661c7a044d1c3001202440228035082a46bc1ef8b5300da02220abd4430e6e0fbc01a91c3008a49041c940b1816200d43db80448163001420a85d90bbe179c87c91c307250226301824b1d7901b6177929323ba50946264033a27e014c3cb86e505f6470c03680b100660114047808d0816193c00291c3008a023c046840b0c8202dc291884f023a02242d982fd052e0a840e281a50bc610544b780d7001a501a019c005238601b405882fb002e00d40198417105231ec20a919106aa0d6425e85d90bc6179c1c990f906f214e404d889702a6372a044d0a505e23304044917f002605ec20a411da38616643ea839906aa4912036c60b08fa1ddc046884f011e169c0488037034e03ec02987970dca0bec3108af7023a0d642628157037a439c45d806d07aa1a0c584837315ba4e4c0e741578eee023c027803723860b240ab859703464c0a0abc2c900a61e5c37281a70c42024425b81c1032a17ec676858716120dcc56e9393037504763bb808d109e023c2d380b7012200dc8e180fb05f6131408e8cbf00122ad42478157059243b43474157834e0bec0de806d0a261a0c1cc81ce806718cc32080171a7e00cc91a80d280f3001433182c90b3241fc03b909b2346437c35e81c10779011e3038474801301e40048639008d0346068860c80f3055c03c8461219a011e0238b3482af2fec0238b3500f224ec0428bd715de3564546414182824e641194047951a2fec023817d187a09bc5774047808e30a20aac4550231011e0aa8119008e033c2ab8c370fa22bba0aacc3d02aa0b4c5774155808e30f403c860727d615149958c37060630cc0d881a081fb4de406740f785a60742068c64f01a1011e0238a1900f230bc07b80091bba177c2868c2f001216c461e8bfb01fa2bbc2d88597059a18ac169896903a103f631d8ab91ab2288a07bcc2f185201e461e80f702320f345eb82a717f503de0048047143216c45cf8cc50012)))) (q (q (q (ReplayFast.packedGroup 6 0x60e8e1804d193e023416e414186360462065ca9315ee270c0cc4077854606cc1524027801a04641438027044e2bdc16f843b00ee1d5c2fe82be80ef00342c4862d05b619ba013c077059a032c0c18a93058a0b4c01382f904ca1ee445081408197003416685890b5a032c10c81a703320b6e24782bfa5e2002214cc6e51142050a146c4ed0b1218b4177825505320a3415882bf0c021264255833324360a140cc875d0b42167c06b802f20ea06ac16d852507d60fa41e18560800b001462e4033800a00ca1aac0050905018e002806286a700142ea434d800a0d921a5c005111505ce0028172849300141244347800a318a1a0c005154d0cf60029330867700148ef4335800a21aa198c00512290c960028a3086470014485431f800a30aa18ec0051af10c5600284508627001448f4167800a059a188c0050a110c1e00288328607001463642ff800a4b4a17ec005252d0bee002922885eb001441642f3800a1fea178c00510b50bbe002881885cb001460e42df800a2b8a163c00518110b160028a86857f001455e42b1800a2cf2156c00516990a9600289fa8547001453542a1800a2e5214cc00516450a5e0028bbe852300145d5428f800a24aa146c00514a10a2e0028a44850f0014634427d800a269213ac005137509be0028a1e84bf001451c4257800a313a12ac00516a1091e0028c6e848700145e14227800a2c3a10dc005184108660028c52841f001456741f5800a276a0e7c00516150716002881483070014557415b800a25f20acc0051421051e0028994825b00144e4411f800a251a07dc00512a503e60028bf080df001406e806f24510376002907281a7038c90d40bd800a16da053c005146901ee244800880e74d2c00440618cf23152029c3ed001101465d8849918850086878837f04bd002e5158269168d0016005807300c20084004800b00c201440fa81a7000a182c0e280530f2e1b9427e87990bd6104c297405180a61e5c3728061000a002c17d85eb16120374069805101f61a0c0d384fd014e259ca1b889d00f502ce006846a80c302cc029879700c2029c372834d15b102ce00280a7010a496203dc5eb19d219ba030c0a70016001404280fb0c2e2c2402987970dca02142f585b100f6069c209866e80a301ec0d38412807b02442da4005801603e42ca800502b601849d8803d0b7a0f3c856811f00a2033c30580530f2e1b3c23e80b304ca0e8484593a3076e0b7a059d2d9146e06b410d40058c160bec005811f00e6014c23e80f90ada1e5c372859501f600f405e9421034e0a5406b8005064900f608f80f90016182c09680d3001a02cca268073007a22ec2b683d4825b014408f92d9019e17ac09680530f2e1b9433785c10c5a28cc9668aa8825b184431b92d9125a47b45f9411f81f2014400585b101ba03ec3058bf3125a483423e40f98c1611f402987970dca002c03d81a700a21884586405180a20bec6cd87970dca033c05380f9052a06b4a0340f981f201440a3800b01ae0614059811e81f301440a3800b05f6029c07c92b30b8a034c15680b2823f18ec17d862b001601ec5f1811f02590146005805100de01ec0d385970592068c0a382fb1b361e5c372862b082604b603d81a7014e45e41914051828e029c096863b00a205643b28c3115c1056617d8d9b0f2e228437293bb050a24940ac88c080a3002c053814705f6366c3d086fd0f2e2284372818300a2002c0e78a22825b002c053814705f6366c3d086fd0f2e228437285f90c560d9c09681830942014456681cf81ba2b62028c0510e9e2c9a0c1c8b500a223ba096c5f90c560bec1b38d9b0f2e22842f591ed124a230445a9217273604b485b83fd0af20afa0a3c183039e0464005807b034e0bec05393511b361e5c37285f90c56104c566814706ce2b6401085b8839f073c0058597059a03bc2e18243030601ec0d382fb01f6029c9a88a2325d249820e7c1cf0307002c2ca8307001616c40538183001202f410782fb0016182c17f9350841f0a3c1078ad8839f002c05382fb00f6069c9a881cf25660bec2fc862b0b720d9a0e7c0a705f6002c03d81a726a2366c3cc862b0bd6008456692e904aa27620c1c183086e002a0c1c00b0042182c113800b0b2a18cc17d860b01f60c944e2819728a2002c17d860b00e611a443e402180160374005807b034e0bec010400b848e002c57e818300160bec6cd87970dca182c48d847d01be2c1a0c1c219039e091c17d800b014e2bf46cd879711421b949a8814303050866067824705f6366c3cb86e50016086454e936f1449091e0058c5e839f182c095800b18be073c16680530f2e2284372800b153a18a410cc00b15f9058e3bb931f260505660ac935e81a7182c0b180d283eb0cf46a98534839f002c5a140518c42069c02841638b2a00348b840dd801a165430586e1245902f6305800d039d0146028807a8017002c2c780a7264a033a036c0d7005731ec004400f8bb601b2005c00f178217e400784ff236e2ee4276800b014d003e13a8119014e014c3ca873d0f2e1de4372876305f6095c10181f5043218ec18992a7034e06d412384ed09de003c0158c7b08fe489407d80d706ba0a442dd82870d9600fc021842b100900ae007824700a61e5c3b182750232341456c400f848e014c3cb8779043218ec2768257014e) (ReplayFast.packedGroup 6 0xb6c33b80f28063014c837402d8b52034c016813300c601bc27b800d0b2e0b241a3831100620d84015853700fa513c50a811680fb034c016813300c601bc029802b001a0374188828709ee069c0dc807d0012016c471407d81ae0d1c278806f01a611f4185835d02c100c606e828700de054410c803106160d7418f403181ba00c2031c3470ada0bf407c8142805b01bc07e802d0cc6116c21a8828805b0d1c01680a701a601bc07e8545062216a4427800d064a054404b85190bc60f1c27a8415006202f2016c3110b5200b201cc325069d00b607e806f068e0544069802d00c60034331845b105200e464b406380de003419280630062014c015800902760202031c06f001a005c1f7830b00fa02340489107082a0dbc8798210805b044c031802c8143014c128406380de03f400680d30a26029c04b80b9032e018a04bc347050e13c418190e7034e01bc07e800d064a0544018802b01ae11f414b89c101b6126457b4031850e0dac10c83ad052241346db8dc306be090a016c06f01fa00341928347050e13c4016812d04be056415285f1012e014c6ce833304dd00b61a3806f01a60a1c278811301fa00341928151005a16043bd877f0e261b542958031014211f404a8214814301bc143834701fa0034192820b0346349c7b9838d122100c6143806f001a0c942c0877f0daa38246dc8e2f03b6033a016c4ff07f2079c0f4802d1c12390c7248031040a010c18283271c5e1c348bf81910e2a145c05d817f1c960eac197842301fe3b1a016c4ff07f208241038f731eee3d4c0168043060a45fc0c883270e1a1c5428b80bb01423e1435b8f8902ff13141ba82ee814300341fc845b0582131407f8f7f1f123b0421180a0822701bc07e800d064a034c1a382870b520c442788dbb0226213c28c8f8b0bc60f1c20a82db284e1c6405382091c99044e873904100de00340bf8373209e068c089837d1bde41520d1c06f001a0a5a0bfc0910eed03f61a382fd0ada034c07c817f01fa059c0c3cc9f1d4d05fe1a382fd0ada050e1eb8335208e03f619682e481f301bc0c388eb02fe11aa079c005019e235414340d38a8e11f400280cf057e073a05ec05301e502e622d8252813302648674079863244f2037c47d039e03e403c828f0c6201bc3d84079839e18c403c808501a603e42f7806f0c7a1bb437c80b9028611f205cc079017200140e7808500de11f419e8198817301bc07c85ef01a6073c03c80850b6218c423e863d0dda096203cc0d300f203f423e80f90b2a073c0d18d5905c901e606980fd01f2073c03c82db017a0b9203cc00508fa198c0b380790596029c19e81cf050e07ac05c91cf033d034e07c8297093a01bc23e80d3039d0cee31e86ed014e4dbc0e740fd88fa03f416d806f0676486c0e7435b85a618ac31e86ed0df212b207ec47d055a03e403781cf069a03f414b849d01a503f60e782e901fa029a189c4a500e502f66ac847c80df073c05e806f04ae0b9407c835b08f901be143858d05ca029c05e806f051e073c123834d0c020ee432c8573062611f21dcc2ad0f721efc37288a10dfa1d3c23e435b86764f7a12cc625014d03ce079800883f303642b041f189920a4423b4139a192003a036c631050a01b485d4083a19a1874a058661039a470c12c8c9f009a46b411c804b112207c40468091060200540099085234e10540fc86dd00a6020c44485ab0f5a386203dccc903264672004c07b001104c616d828f055a04e412b41259c663bf40988e8c81e70314092930501e50c1e2c58b4885eb3cb479484731dd90bce18382f4838b0bcc22c921b0389047e151820f0696486a07dc0fb023e056c1ad827c876b035c15d847c876717c4053829709420c9418189c1095e059c18e43138626067a1cac15b0546083c19c819880f74c0403d438f8be211f21a7c9c108f90d1602f8008836716442f681b300ee4d3c162433780a6104218fd285048d07be1dc836e836f0e3c7fe417385b618bc2f6835f20ee0d3a0b1c199039d018e0d3816706060cdc0b9832505b6018a099c6630266058c1648537068a0c440f74163826606dc2cb82c902c504ce1ca85670a8e0c7c09983110b5236fa18fc547068e00140b3831f07650e560028323019e0d1c0b3839508f90ece27580a7269a11f2140c28f039e11e4172421d893a113c18c840e82cf08740b3818481bf024c140814101be23420b3c3b301ae502c87893ab02cd0ece06b882887333b4c0808f12871f400c2398efc80c72704031434f84ae2c4c1724339800a06c423e425da816097217ec385019d086617e8219094e086a148c48f09260a42193c339064d0cbe19c832e82330d3c08c435186a20462194c32902310cae195811886870d0c08c43858aa204621bcc55702310d261a48118867f0cfc08c437788860462196c32d02310dd623784c686df11bc1ba436b88de0dda1b3c46f13d90026246800886cb0dbc00443618c66002214dc6010535093e1278a54863710cc18d41a387f2068a1a2c6330689057e248815e8637125c43842178b2e085a0d1c2db010a124416581a300110bbe8e3800885bb126413e42db85de0b74006831b05ba073c23e82db019d0c6e2c1800485df0a5c250828e85bb03e424f828e82ff165428d817f19210b6e00681190aae0afe3e88286844f3f4c77d84731fb1)) (q (ReplayFast.packedGroup 6 0xc748a3830300123f147d9813b06aa0d04712838d138100ce02d8344806300bc0378303034e003c07380e901ae00740298361000a06341928029063a09ec0258d9d127a3f1408f846d1f8e0e2401c402f80de0074029800f000a105406b802f23fe21140d3847d052a1ba436380cf063a0792017c01d06c200140378053082a104400782cf0752020426e84db01d6084200ec2ff0039009e1728247052e0f9c2588032803b091c00e81cf05ca0e3c889401d801e001403782db092600740ac82a503ea09240968601096247fc8608285034e4b0a00ec1cf09260b6c002806f08fa02cc0d391ff052d0016002807d00c6091c018802f003a124c03b82a5041e02cc151401d848e00c401384b107ce1804007802f05f6018c315801d000a17b463e923922261cf4124828b084e015c2174027805e0bec0188063048e01f400282a1004e056416f82c5092606cc0cc40578bda18f4376810324b900be23e802f059a11f4018824700fa00142f6828709da016424982a100ae083c30083e709620e0a02cc2fb00c6091c00285ed06b6073a018c07d064601bc029803100fa016416d82f3015a02bc093834a815f01bc029836102ad02b61a381cf000a11f45b280ce80b3016412b806f05de00c2036c0af05c901660e78063048e00142f6862b18fa418417c82e480af018c03e824305a6083a018c47d048e015c03e81cf052e018c169807d064600142f6806f05ca0cf49a791d9006204343dd80ae80af11f40178247039e01f414b847d00de001403182cd05a6080c00e814105ca0bc4300805700da1c0c3dc805926f6196405780ad074605b4120810d090a0ce4336406d85a619ea02cc60106ee0b4c38187210f724dec08c8659218202a40b68379048212cc242402f860601f419180050bda0b6c31e86fd0dda0a3c123806300fa0c8c181824b22561d3c0e7402784360b4c16f401d800a003c037804300da11f400e81cf005e016400682990eae1ee405c8027165a0954158873906560cb4255861f0e3a134c26a82d902360d0c2bf8b370d45009e036801d005e01642cc806f000a17b401340b980da007401780590b3201bc00285ed004e003c158848f06c2096a02cc02f039e11f419180590672034a02cc02f000a01bc23e806d0bda02e4007801d059a0a1c1468323039e09d402c835a81730014150858f001e00bc0e7806d003a0b3423e80050bda2cb410d82a1058e12641ad402f848e02e40e7806d003a0b3423e800f005e0d34446867b0f7100be03180bb00fa073c036801d059a11f403780050bda02f41b0815706460d6c1798127005e0b9205ec1cf05a601f405c847d050a01b400e82cd060600142f680bd0c820a1c19180f709da124c150860107ce1a9a05ec0bb00fa073c036801d059a11f403780050bda055c191835b05e6124c093802f054102ee03e80b900de00142f683df00a600cc14b40b980de02e40e7800f08fa001417282ad005f0b4c01740b980de02e402984b105c902e66ce806e80fb01f400e40b380de18843719061050a0b4c8ec945d021a051c057c601218212942588210805f015c300804306560ca401790c10cb2129425884b50482084408691d905d60aec0d581b5015207e202bc55d00ae1294258810d042100be3dc87bf0dca228437e8621160e1e24161937b035600bc06c823b02920aca050d105182d01b60e780a100de0b6c123847d051e02bc17d806c815f340c17240a1839e003c1a64081816601ba031c00f0559017e00782b8803b04ac007c06f003a014c0078d9d005b327c015401d801e059c172847d01de091c2588280801f033c007801d0b2a165c1a583030b0e11f42f8833a803b003c2c3802d08fa0d2c00e405985ba056a016c00f00de1904016805902ae003423e8063109e1b0a02cc06f00a608641d6805f001a16642b7867700b206f47c3405f80de014c10c83df235e161c050400f80de020405c91af0646003c04f805f07be014c10c80a1852200cc1ca401d803a058a04fc36104320eb46b4405f801e02e4016806f02ae017c10c83ad0bba00747b0405f805a020423e80b900de028402f809f042202bc1b280bc815f0a1c037802d02ae1774304837323a2005c27c811d026a04ec2408283059615140578729046902be00280590d31027e02f8081220e02641db809f00de43bc8e840a1805a055c00780b90c1201bc0508099015e0eec14380650bba00747ad400f8176020405c8323235e036c10c8291072a003c1ef8033a0f60a1a00ec339019d003e05c80810646036c1488395075a08640078d810716470c64d400f8172020419180db05220e5412391af000a00b4304806f050e213c276835f003a00cc0078172806701bc14190c9053600cc163401d8c12007427c811d03de15f206dc08101720c8c037802b01ae07141b0802d00a6055c0a9847d000a0c0c3048287017a066c27c811d05961ca41418111037615143da80fa817b00ac02983610c1204e405e40bb810202e403780bb00a640f404080b9064646bc06d8339028e056c13a827d093221ca06dc47d0172020419181cf01a70d2c0cc40bb864646bc181829101760ce40b1847c8177051c13e926b03e102e601680979caa13cc3064081805a01bc00680810dc2156a040c06f001a15bc33b807d00b206f423588da80fb01bc00681fc80c7) (ReplayFast.packedGroup 6 0x141e6806f11764fea037c00500de0b341e6857080df00141e680ec809f50c44fa4041800a043c038856500de333400280e71d52013c741806f00e201141cb8615022232dc00f80230162064c0ca8e771cfe01041388ea51d42397c75686b70152053c1d580a081cf0014037810f00e2159401b81c1000a043c0388ea5074a039c88d806f01d2080c2b18181032a39fc0f985a91d61039e0278e8300de370473b823d008a397c0548ea5008612ec0a5814d1ca60a7c74c404f809e01be73780fb019e3a0c03780e700d2001408780710ac64fdc758856500c101be0028069021e01c42b18565022201bc9fb81b100c23ac207dc0cf000a099473780e9021e01c42b181db1cee34b48e1822c81d301a4002810f00e2159413d8e83011606f44598e6e814b01a404581b1116e1f1a038c06900e23abc13d811e811301a44f8407180d200140878119265603ec0528eaf196e0114067811d1d06397c0b484c51d5a31442668eab0c3603a4166817b028a0224038822a8233029475781191d623a942908c64823303ec75780cf0982047474140fb80d23abc4c1811e81d301a448b8e5e814b0014034810f008a029401493ea814b0444052806f01f602140928ead0956046474180e9019e018c621411982323aba092c0691d5e0264883827f023f3a0c08cc11d019d03ee0348eaf021e033c08e8e8301d2046407d8e5e823330342a58119180d04760ef81e11cee37047374119827e001208bcc1109523002089c4b1094e3142088c0052886043e0028ea1021e3abc1cb82f71d49043e0878b851d05043e08782391cdd03a603480b504f6165c3bb851a814b03a40528bdf00de04442c48bec81d303a40528bdf00de0446002806917ce033c03a81050a1e266413d8a05035a08e47a640e980d200140528bdf00de181c0678107164e03a4002932b17d62d9456c4107800a15149f58378820b020447740fd810223a2052c069014a13240428b271d960b4c56c40a5887e2f3a037c06f014a0414034806f014a03f40888b2681fb01a4593817d099202142188aff0ebe1bf49bd8a3e814b041c03784c9010a112c07e806900de112c26480850226045c5968601095613ec1f084d3049a1d5c3ac87330e1e35c421482630202029208bc11305ae0b542258aff0eb21c3c3ab873302fa2a14052c00500d2011430e844b0992180425584fb1bda4f3c8e18f2d01322ddc7978dfb1e1602941224113889602e4088c17d1e55041e168806f099202141308069099202145968a6f08963b2a082c43f14dd040e0348b2c81fb01a41c08f1d01f705f459640f98d42135a077c0ef1f620784079ccc10a2903be0ee81db19823f72037c06f152503ae227809306a101be002806f08c203869fe800480df29ec05c80eb019e01bc1bc80e1153a13cc06840e181da228c070816f1cbd03ae05c80e9800a01a432f8045193e2e140258979009a004c30e808d26d203fc6e68d0a81cf06c4556407780d204ba010c021037901167898045200204140838ed30eda3a32022c00501ce03a48e1845f01d60e64746803527f6489c0768045018a508c04885bd220e01dc03940eb800a01a4073845f01d2470c789876d19b63a3409e812500da05f415e40e9800a037423080e7993e012c0268e8d0026023407f839881bb25dc00240db870a319206cc0530822001422f802c817b035c05e806918a205f45a740bd800a033c05e800d079a08c40348bb501b603645298b3f164a12644e040db93ba272c510921a81b344d438186e5045e0a5454b803b154102f605e810b0d361a7c372870701b244d4034937114a503664ee8b071395034e03481bd04620e8413d8f4e817b0ddc0aa8c0a81770cb460f40b980d2293a059c06904ee293a040c069164e020453d40afa4462b62056c069133102060c28bf30f022b6202fc069030a017a034c005056e00140408068814f024c206409f8bfe180460940958956311a041d30f171102068668359228501f619f811b1d5d01a600280690c7203b4866846502ce3a243d78e8b02363a3203bc371036d01be17e8aa280db04dc5494069800a433422f806900da190c041800500da01a48668d0108be327c957406d800a433403491ad0c3a19841804069a2860012031c1b107b1017e4f889a680b7038c187806880b301645938d59157501661ec8bf309162b6202bcbe7181a2d0c54e82a718bd00e66328b471826122c58040339ab22bda018c00527e60a4a017c41d182500ae13d8507130e089a013c3a71e463cac08d8f26803b129c2548a88801f2bdc54988f71172302a004c0cf03622bf2002c009001e001400e85b10629007600782ad048e00ac16d81cf05a611f42f8806f004e014c00e810d076a105200ec06f003a0014004859706c20cdc10884db286100ae0e7824701ba11f42f8862b18fa44ac33787b900de0b4c9cd810d00d9007600e800f000a01bc00482170572027a00ec00f06290026031802f0012007423e80a7051e02541d9401d801201bc00e800f08fa029c123862b0056035c198813080130074004806f000a014c01983c70062193c2614031805e003c23e85f106060c94018814501ae017c18e827b052e0d4c7e2838d1c4900c601792e48013439c037801d005601bc00e80532512069c0178033064a0d8400780d701ce00c40c682290052))) (q (q (ReplayFast.packedGroup 6 0x1e03f80071822039c00d846500ee024408980d8800f006c232807f000e040c09a832d095602567fb83ad0059001e00d8465028e02541d6809906c2014c00381571c3d025600d846500fe024404a811700590256089802c81233c5c0be8c01065a3fda03fc01b18262a64620812d18ae0a9c0be84ab17ca050c03dcf1700ef441c026406f9da23c440808e8a80cf0f5c8f0804480cb021400d843107ae01140518653006a2e2201bd1c300563d0201ac17d00b5005e00d814321e2327c026804b0f5e00b404680910026005c02281210dba01bc0558392805f022472d401b816a006c1ab80c4804310942eb400b8016033a00dc01b004205140aa8125021e047c06640259aa2439c45d803724660092010c0b50036051c088811d0a8a037408f8045005e008401a80c71f9500d60a3810f0c7e037404c80948043006c0de8021023e132c4e18f5900ee3d12017c1470222047404d809d021e18fc03f81a50355006e00d807f028e043c00d81dd013a044405a811d0c9218fc323807b26c201940dd401b805e034c05a814702220d5c00d8044805f02d405e817f016d006e05a8147022202f4087863f01ba008403d806701920a24311816b12de006c8078ff7005e3b5a00dc11d09962a4c5ef8af701ea100c00d8123010e00d42e480f081eb3fb407a8ff2819302d405e807b00ce0374010876d082e03245498bdf01c6048e7488e931d1603d620c85271825034e06e807b05c102de0a38111016a047405e810f0c9218fc323807b0efa07dc9b081ba816b051c08780dd016a02da064c4d109963c5a03dc0d300f605a40ee86c080f7034c07a8147021e1924323811101ba032403d40f5828e044406e8d2d043e049405b40d3828e037408781110c8e19240698d2d024a060405b40d39b8208d2068d247061213ac55140cd829602da064c11d016d031e806811d037a022c4598f60812b033404a84c4817b04940aa40bb99063fea05bc021016e0f5c022830d01ea3fb205bc02101760c3405b8577008902de878830d05ee01147f78fc5016e10641ed81ef07621f5205dc0211fda03d40e6804480ef10640f7402180ee02ec0a2810f0c92191c0aa812503723f2487880211ebe08dc459808a817701dc0aa8125028a043c05ac1dd016a0dfc87881de80ef01dc8039107013202f4099900b019e02ec7dc80c701d2034c7ff857b18d5031e03b9007220e026409980bd2016359c06480cf01763ee40228d6501a2034c7ff8c830f4e15ec06381472012043c091864707222ee2091c0a302e2047403040bb9f9234b403380bb153609cc01b8195201204740e040d3876e398a068c077200e02f4805812b0197167409740c9a20e0264a2387ab0df602560b281aa80ef01dc609809518c902ee0c78a9a80ef16a4252900b1fea388c03b93770b3a0aa476a8423183101de0639009017601dc32380c880ef01dc064c147021d02ee08e80ba80ef192469680d300ee34ac03d40c78a8a03160a38110817b026465640738632028c5ef4027817a08e40db8149017a048c91980730096004c026802701a2023c04685e503b203fc09c82b4804f022401340c3840208b205ec647029e4492039c14b09bd01be48980a311b901a60a584e280830f4c070403d8282024c18c813c805719242b8401f803e0114020802900561db40a188b1056a058c50b402b803e010450b814727f6030c06381630569008e0228f7d02323de200fc04100de01144258a171982470c0478091007a007c07693fb0052118c913905702ba07641fa815b161208b404292ad019619c4364910700820324062807323420bd40be8d130281007e0228041142e470c01e8091011e43bc660806f1096050c006876d01c20a740348d2d03b2062c116801f0046014c3d6836706e20bd42d7802b017a07e47bd40bd8c5e07e405e86551efd01a60208143109e00d40ea923c80b301a402c405780d2015a01cc069007100ae034802a80eb01a4183403d80d200f2002c0750009002e034800a808f011c00241f980d2252a0fac585000907ce12e800483e311ec002407f80d201fa0f7c069130d07ae20d80048247048c00241e988e200120f3c06907410786202800483bf01a44f7402980d200a2045c069011507760348982839f01a44c2416980d205a20e2c8d9000906e61368004836f374c00241b5924200120d9c293000906ae4558004834701a447d419b80d2467a0ccc3cd0009065e6eb800483273774002419196b600120c6c0690f8d0606034891882ff01a49fb417380d237d20b3d3eb0009058e034936882c337c4002415ba65600120acc5cd0009055e03490d082ab15d4002415388c200120a8c51d0009053e30c80048297197c00241498c2a00120a3c6070009051630280048287117c002414180d22c9a09fc069164104f60348b1e827701a4460413980d20b8a09bc069168504d60348b38826701a413f413180d2292a097c069169104b60348b40825701a45a341278abe0012092c5630009047e034827a823b159400241198c3a0012088c4210009043e20f800481f701a44de40f380d2278a077c069167503a60348b4e81cf01a45a240b18c360012050c45d000901c60348aba80df00141e6806f00d2285c8e1803d142e023c9fd90570192031c61a406f800a159403780ef1e723df40ef80f280df) (ReplayFast.packedGroup 6 0x74028805324460b4c3c082e902f2067c3e688fd124a07b40184053808a113c00e862b15c22c14029863b0b120f6457e81a72841014e007819d0922074445a40518012113c01f8a23009f4ba4007403f889e488c58381790dd61b9434f86c90e06042410e8ce1007e2e4c1338030808b002400e85f1179e04143008045059a2b641698b0705d21b8c8598b8915720aec8308de1021a43041899318808b00240678037807228140d68d9115b100d600e803500121324042801d08960c3c153870302e6431201ac00902fa02ba016c009074e021402d810b01f2041434f83bf261e1c1c01b91691711009e1bc80a6803b00245f980e9003a052c60f83e10872051c0b38233004e2c344a18d5906c2127c0bd892c804f033c51b81e7035a0a541b186e901261b1c62f81e50b2a025c06d401d983e00240428439006a3142007c3690b7e17046ae400d820a0026004800f00ae0142004c00f02861044016807301ae003c006804502b206641ef85df00a618bc02780091526123c00e8a43152601f42f6866f0f722ab45518005004d01f6550813109162a0a004c00900fa2bda004c48f243618bc00489c0809f01142c3804e80fb2c1c85982850be218bc0438de112ea2e3c5d28baf174501ce0078143082d00b600781430b25003e0e6802d00e6014403f807d0226003c081407d80a20eb403e407f80a20eb40398c5115262bdc03f811300fb01f402f844480ff17c4081899105a64de450482e9059a2e3c60284930b160d6a03ec07d20a640e419f904480fb01f41a48343206501f681f811b209501ce264844500be00b41d68183039a01f4044807280fb132408984a902062b945448177120101ce7968f3306923c9202bc143008a0d5c7b1815080a3011405084e6808b0114323800d0735011603e80cf00fe052c02b804517822ab462f8c5101d206a40d8817d087e343c039404580fa470c067807f029618ac02280b9026e03bc09f81b1087e12ac2c78499038e04ec1098f40808b01f403f814b00a22a4c54e8a6902fa10fc2f68499008901f60818a85183e014603e807f181a46dc028407f80ca191c0cc912480a317c40a5862b190a014467c8c4280fb033c31581b100fa015c5c9858f00e501f6315807f0b1e01f203fc14b1752122c566407d80ae01ca03dc0d70806105c0564077a38603546fe8f4d1e922c647a5406f8042022c66b876b0dda0a54030c8b70171001600285450b3a168c28f8aa500ee0474067812f00c206c41c3806f160901de2ce8aa500ee001402f85450a3e04bc0678a2f04d206b40f286c50dca0a5406b80e3082e40da03bc04b009a470c11c8b85002a023c061406f9b224d4c37381e304d605b40c44005800a01dc2ce851f0f4e2fb406780e3070a01bc0c340058b3a01ec0028aa480f701dc28f9034800b01ec00280cb00ee021428f8c8302fa112c008830f0caa33da008c17d089600448a4407b80ee033c065859d0a3e01845f681470f4e059c0d880e3190615040be844b0e061d5c8a48655218901de0f980cb0b3a147c60c8c8309162c12039c4170822035c0298493138101be64f81cd00fa3a8a013c09f0cad001e013800680cf07ac0034065829e001a02fc119000d016614f800680af02c40034047828200e495e40459526075c44d8a84807b038c07d40398282015450240378282281402a82ec805f470c3278972805705f4549402980aa28dc0e78007005201540178a1d005607d43f2826704d60ddc0188a0501421112018c60105a63d741428d5901c6448c248922305761a6c3dc816d0212196486080c1075e0832017c48b039d00ae02a808b22b21b8c830802b143a0be40e7402b800e022c1698021037a051c083802b0232054c7b78163009900ae0a3814b01c203540a8401b953a317c3c08afc802f080c0fa90f10096013411c81ff088d004e1128102800f001c0da801b02a6033c00b80d70026340488a80570f5e07c4046804501fe00ac037811b00423d5a015c01b02a606d488a80d7038a00ac0fe806b01be431a009c0070036054c009804a802f033c003801b02a6005c64f801b02a606d42b4851f0472399c87887af00063a2c74481af0089005e003801b02a6052c0d98056800f001c00b8037030600dc878803100361ebc64f8045143600bc7448073007a01945d440378036050c0928037008d005e00d80590036005c232402f80da0f5c033804501c6020a015cecf1d1204047874007828e001c27f802b096e35048e082af0bce17840ba402b80be00e400d8143000e0d64023880b0a06040401b802b005d017e66d805f0072006c0a1807706b2011a03bc6490a0a373a02fc039003601660a1805e80af0134025808f011a005400981d901fe04e415540398036119400384ff0ad2011c3249253002d001e003807700ae00e40748c6502fa0cb47884039800e01dc02b84ab00720cb4095817d00f500e602b80770956006c003809508c9001e03b8057000e006c0a1808500722c2408e801b028601fc5568bf318d6016492f81a70b1619f203fc07f028204bc2ce87bc80ff12ac00d8431091605f426a87570e662b6468d8a4280ef015c0038c4700ee0cb42d480ba80ef2a4c00d8143023a0db402381a7257d015e6038c1f1826040c0be80570b3a306202bc09f02064cb457040079886001c00d814300ad)) (q (ReplayFast.packedGroup 6 0x8c46a8018801300245ef40238012021200dc009028100660048bec802f00245f5400d80122b52002c009000a03f400180150032246a002c02300120014009805f002a033c27383bf020a004c2a28093022a1c840754005801202140678009020a002400a8185004d000e00a8137019e004c2a280710fa204ba000c0010006001409b4003800a006c00a80030002246c28f82cd0026005c2e48c5f236e003495d801d80122f9a006c5f106b62bf2002c01300ce00240038003003a03b4006818500090076003850e8037002400080150252007404080e50035007600481290102001c00cc44f00a10016009805f011219d47304003800628dc00a8003019e079c0d680090026151402e829517361ba2001c0cf0032001428f801d0026001c02f8002803b00040458013023e06f40108077032d000e22780030039006606780150032002483e8014803300240a080050bfe42fc56c40018012006400092f5001200640a08025000a00542ff80cf036242fc2a580010c560c2400492e88003033c01180090032050401280050bfe00542a581b1217e00a4006817b15ae068438582d106ba0002014c009003205040128005002a17fc0d890bf0012152c0a0838713a5009600c800917e5006600a80e30031008e03280128033005406780290a9606c42a084eb0be200640118439005608842858635062e0c841fd82950dc6307c2ff8279004900ae00a83e3019d00a60d883c4804700642a581b10a8213ac011850b062e0c8484882950dd61b248e5840907ca307c012c7b90ede001432b85290a560eac02181c903a60cba011c7690ed61b2437692068033152c2758093039500560678019002600540938aa280330064549801f80ce004a00ecb850a223f7a00ccaad017217fc002817d265a290a00bc5690025005654e8aad002a005c08f84ff037a02e4111801300ca017c0108f4f003207a49a040198026017c05c80170446047c27f81bd00423d3c3158015080e151406884011e91005e0048aad0026019453d8017000a2a8c00e8019085a12440e84019801229ec009805f00ca07a40498545003100760048a7b0026017c0328005154607a4049854514d2127400ccb371549005e556801300ca017c00e801703d2002453d80930026017c2a28019152601a4252865d0f721d8c8498aa48033002453d831b1509005e0048aad148629ec05c862b0026151427f8569154617fc440932d14d205840154015801229ea005c1250025001e08e80128007000c0048013193e0494005811d142e035c067854501da00bc2de89f500dd000e0f380030012033c03080390026017c06a80e300b2001c0de802108ad001e00480390026017c08e8127000e113c005878b000a3ad2001c013002e00541ab801923860024009811d037a00e406780610042038c00f80031cd62c64736401983ce004c00a8125001617fc08e83570c5600240458039019e06f4052823f04ca004c02f85451e0639c496e8f7100463dd4054814d03360c8418b83ff00860e7c29687db0976072405f8532802b002401c80cf0026017c87880250096013400a844f011e00a400c8e7101c602e200cc05f03b600640fd8e048053004c02f88b705ce4d7200cc05f007a063473c812703b1005e067801300be006478f8e5d00f63c6a009c009028e00c40b38013030a143c00480cf002600a400b80e3006e0502018c009005218ac00b801301c605042f8808500da05f401892f9008d00c60048013030a005c071814100da05f404280290c560b340188be70b2e16c456c8ab901ed00c600480cf028206c43738ad88053002400b805d002500760598aac802f2ab405980090026005c0428a93155a29ec2258a850e8204046684017802e2a140a5814702ce271c55680b9019e484c300870120c2430425281cd09c9005e5568a85001229ec55280090c02004c06b80170cb206148fd82cd00d6056c02440178872004c3dc8733002e051c0b38a69093a01e200bc0090f72052c0c287450e66057c0e840138012005c0098aad14f602e43158a43003a113c014816f02fa228c549814b150a093c716849d0922074453440298d3a4dea00ecaad0172051c0b38a9309162a1200bc013002e018406740178012005c08f80cf003a3a140e180211ea100760678017002600740048085138e2ab405c8a9d152618ac01d401d819e005c0098147020e2a7200bc0090026005c5498aad14f602e40be91551509005e0098aad0172290c169800900262ab454286010172271c0a3811f00aa449c00b800520ae1cc40f08aa28027002400e80290282004c08183e1087218040a38167019e00c407981ad052a0d8c3718319012604fc09b930b00e213a48ea40318012033c0148013028e059c0a0810308720f840a58031026e01c40c88d5906c2127c0c9813a806300240a081b101260d8a009c0090052050401880cf006604dc0d880128067002401481410062112c042800f0066007403a813f0b6204ec33381028067002401481410062112c04281a3001d00c607780298052011401a8c07001202140194029819e00240a58045003a051c0b3844f0062047c01f802913b22b840d683e106c6024c57e80170b2a06fc28d4029960e00a4672403f8012113c01f9311009d00c60a38167029600c2028c49f02de016a018c045089e) (q (ReplayFast.packedGroup 3 0x38c0b091b7001e12745db40038002004c0118c130012000c0038c410012008c00a80631341000e00384ab002a0044001400980360024245800c802700046324007800e001600f80050026049c0008c47000a004c0938015000204ac00b80e302fa00b2002cb0900320054071801d004a00640028003002a317c013839d0041009e0148027176100a62298afc804f0dec18c91b70ad5008600980cf00be006401081bd023e113c7a740258026017c00c8023093a2ec4020804c803b033c00c8005002a004c2a28093022a1c8402f801d004603841df80ea803b004c2a2802714fa0c2200cc01d002a033c00f80130a8a) (ReplayFast.packedGroup 0 0x140058001002e00046098005000e000c0008439002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29432 : (runProg 6 (evenMask 217) (s29432,get4 s29432 0) p29432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h93 h98 h99 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s29432 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4380 u93 93),(R Z7759 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5271,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2147,(R Z5796 u107 107),Z2147,Z2147⟩,⟨(R u57 Z3030 57),Z6950,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z298,Z4926,Z298,Z298⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5382 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2332,Z6030,Z2332,Z2332⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5028 u107 107) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1658 u80 80),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2564,(R (R Z6312 u28 28) u80 80),Z2564,Z2564⟩,⟨Z3614,(R (R Z7401 u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z811,(R (R Z5148 u84 84) u107 107),Z811,Z811⟩,⟨Z1927,(R Z5708 u107 107),Z1927,Z1927⟩,⟨Z2741,(R Z6620 u98 98),Z2741,Z2741⟩,⟨Z3818,Z7561,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4491,(R Z7779 u99 99),(R u65 Z32 65)⟩,⟨Z1106,(R Z5297 u127 127),Z1106,Z1106⟩,⟨Z2206,(R (R Z5816 u107 107) u127 127),Z2206,Z2206⟩,⟨Z3119,Z6979,Z3119,Z3119⟩⟩,⟨⟨Z334,(R (R Z4948 u90 90) u117 117),Z334,Z334⟩,⟨(R u91 Z1374 91),(R (R Z5407 u90 90) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2368 62),Z6102,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3439,(R Z7147 u98 98),Z3439,Z3439⟩⟩,⟨⟨Z647,(R (R Z5048 u56 56) u120 120),Z647,Z647⟩,⟨Z1732,(R (R Z5605 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2619,Z6384,Z2619,Z2619⟩,⟨Z3653,(R Z7459 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z854 65),(R Z5173 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z5731 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2840,Z6678,Z2840,Z2840⟩,⟨Z3864,(R Z7594 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7817 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z5838,Z2250,Z2250⟩,⟨(R u126 Z3197 126),(R (R Z7009 u98 98) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4988 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R (R Z5528 u93 93) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6172,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3506,Z7214,Z3506,Z3506⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5068 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1823,Z5638,Z1823,Z1823⟩,⟨(R Z2664 u99 99),Z6452,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3722,Z7508,Z3722,Z3722⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5198 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2041,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2944 57),Z6884,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4067 u93 93),Z7674,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R Z4904 u84 84),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5365 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2285,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2285,Z2285⟩,⟨(R u126 Z3303 126),(R Z7078 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5011 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6256 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3551,Z7261,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z746 71),(R Z5120 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,(R (R Z5669 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2695,Z6532,Z2695,Z2695⟩,⟨Z3775,(R Z7528 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z983,Z5241,Z983,Z983⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z6900,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4219 u107 107),(R (R Z7733 u28 28) u98 98),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4391 u93 93),(R Z7764 u28 28),(R u1 Z15 1)⟩,⟨Z1082,(R Z5278 u107 107),Z1082,Z1082⟩,⟨Z2159,(R Z5800 u107 107),Z2159,Z2159⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6958,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4930,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2344 u110 110),(R Z6044 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3382,(R (R Z7129 u28 28) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R Z5033 u56 56) u120 120),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R u1 Z1672 1),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2582,(R Z6330 u80 80),Z2582,Z2582⟩,⟨Z3619,(R Z7435 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5153 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1935,(R (R Z5714 u56 56) u120 120),Z1935,Z1935⟩,⟨(R u62 Z2777 62),(R Z6636 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,Z7565,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4528,Z7791,(R u1 Z40 1)⟩,⟨Z1115,(R Z5302 u127 127),Z1115,Z1115⟩,⟨Z2212,(R (R Z5820 u56 56) u120 120),Z2212,Z2212⟩,⟨Z3124,Z6986,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z342 7),(R Z4966 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1384 91),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,(R Z6112 u80 80),Z2404,Z2404⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R Z5053 u117 117) u127 127),Z652,Z652⟩,⟨Z1767,(R Z5616 u127 127),Z1767,Z1767⟩,⟨Z2634,Z6400,Z2634,Z2634⟩,⟨Z3670,(R Z7474 u80 80),Z3670,Z3670⟩⟩,⟨⟨Z868,(R (R (R Z5180 u56 56) u84 84) u120 120),Z868,Z868⟩,⟨(R u7 Z1993 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6690,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3874,Z7600,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4635 u117 117),(R Z7828 u99 99),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5341 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z5846 u127 127),Z2254,Z2254⟩,⟨(R u126 Z3203 126),(R Z7021 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4994,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z5535 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z6196 u28 28),Z2454,Z2454⟩,⟨Z3519,Z7239,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5072 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1830,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1830,Z1830⟩,⟨Z2669,Z6472,Z2669,Z2669⟩,⟨Z3738,(R Z7514 u98 98),Z3738,Z3738⟩⟩,⟨⟨Z921,(R Z5206 u90 90),Z921,Z921⟩,⟨(R Z2055 u56 56),(R Z5755 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2948 57),Z6888,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4091,(R Z7693 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z270,(R Z4909 u84 84),Z270,Z270⟩,⟨Z1193,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3318,Z7086,Z3318,Z3318⟩⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,⟨Z3568,(R (R Z7297 u28 28) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z759 12),(R Z5128 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1897,(R Z5678 u107 107),Z1897,Z1897⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6560 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,Z7534,Z3782,Z3782⟩⟩,⟨⟨Z1030,(R Z5254 u117 117),Z1030,Z1030⟩,⟨(R u57 Z2097 57),Z5777,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2964 121),(R Z6910 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4251 u127 127),(R Z7738 u28 28),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7768 u28 28),(R u65 Z20 65)⟩,⟨Z1095,(R Z5283 u107 107),Z1095,Z1095⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z5806 u107 107) u127 127),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6968,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4938 u90 90) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5397 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6060,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R Z7134 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z5038 u117 117),Z615,Z615⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5589 u107 107),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2590,(R Z6338 u80 80),Z2590,Z2590⟩,⟨Z3635,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5158 u84 84) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5721 u107 107) u117 117),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u62 Z2790 62),(R Z6648 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3841,Z7579,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4579 u56 56) u120 120),(R (R Z7799 u98 98) u99 99),(R u1 Z45 1)⟩,⟨Z1125,(R Z5308 u117 117),Z1125,Z1125⟩,⟨Z2242,(R Z5828 u117 117),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4972 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1391 91),(R Z5510 u93 93),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,(R Z6132 u28 28),Z2413,Z2413⟩,⟨Z3458,Z7166,Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R Z5059 u84 84) u93 93),Z657,Z657⟩,⟨Z1788,(R (R Z5624 u107 107) u127 127),Z1788,Z1788⟩,⟨Z2644,(R Z6420 u98 98),Z2644,Z2644⟩,⟨Z3696,(R Z7484 u80 80),Z3696,Z3696⟩⟩,⟨⟨Z879,(R Z5185 u84 84),Z879,Z879⟩,⟨(R u71 Z2007 71),(R (R Z5740 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6700,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3878,Z7625,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4663 u56 56) u120 120),Z7844,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5350 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2258 12),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7044,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z5002,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5541 u93 93) u127 127),Z1553,Z1553⟩,⟨Z2472,Z6224,Z2472,Z2472⟩,⟨Z3530,(R (R Z7250 u28 28) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1844 u4 4),(R Z5652 u127 127),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2676,Z6492,Z2676,Z2676⟩,⟨Z3749,Z7520,Z3749,Z3749⟩⟩,⟨⟨(R Z943 u27 27),(R Z5224 u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2069,(R Z5759 u107 107),Z2069,Z2069⟩,⟨(R u121 Z2952 121),Z6892,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4121 u84 84),(R Z7698 u99 99),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨Z290,(R Z4913 u84 84),Z290,Z290⟩,⟨(R Z1206 u56 56),(R Z5374 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2304,Z5878,Z2304,Z2304⟩,⟨Z3322,Z7091,Z3322,Z3322⟩⟩,⟨⟨(R Z491 u90 90),Z5019,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1637,(R Z5564 u93 93),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6288,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z7335 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5139 u84 84) u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1919,Z5691,Z1919,Z1919⟩,⟨Z2722,(R Z6576 u99 99),Z2722,Z2722⟩,⟨Z3787,(R Z7542 u98 98),Z3787,Z3787⟩⟩,⟨⟨Z1044,Z5260,Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z5786 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6923,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4283 u90 90),(R (R Z7746 u28 28) u98 98),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4461,(R Z7774 u98 98),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R (R Z5289 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2194,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2194,Z2194⟩,⟨Z3115,(R Z6975 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4943 u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1369 91),(R Z5403 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2362 62),Z6080,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z7140,Z3428,Z3428⟩⟩,⟨⟨Z625,(R Z5043 u117 117),Z625,Z625⟩,⟨Z1723,Z5596,Z1723,Z1723⟩,⟨(R Z2610 u98 98),Z6356,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3645,(R (R Z7451 u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R Z5165 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5725,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u126 Z2818 126),Z6664,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R (R Z7590 u28 28) u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4591 u107 107),(R Z7809 u98 98),(R u65 Z66 65)⟩,⟨Z1129,(R Z5312 u127 127),Z1129,Z1129⟩,⟨(R u12 Z2246 12),(R (R Z5834 u117 117) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3189 62),(R Z7002 u99 99),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4981,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5517 u93 93) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2425,Z6154,Z2425,Z2425⟩,⟨Z3500,Z7176,Z3500,Z3500⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5064 u84 84) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨(R Z2660 u99 99),Z6436,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3713,Z7496,Z3713,Z3713⟩⟩,⟨⟨Z909,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z909,Z909⟩,⟨(R u71 Z2019 71),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z6708,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,(R Z7648 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7852,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5357 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2262 12),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3233 u64 64),(R Z7068 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z443 12),Z5007,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1568,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1568,Z1568⟩,⟨Z2485,Z6240,Z2485,Z2485⟩,⟨Z3546,(R Z7255 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5108 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u68 Z1864 68),(R (R Z5660 u56 56) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2686,Z6516,Z2686,Z2686⟩,⟨Z3760,(R (R Z7524 u28 28) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2079 u120 120),Z5766,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2956 121),Z6896,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4151 u84 84),Z7702,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨Z294,(R (R (R Z4918 u56 56) u84 84) u120 120),Z294,Z294⟩,⟨(R Z1229 u84 84),(R (R Z5378 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2318,Z5930,Z2318,Z2318⟩,⟨Z3328,Z7103,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z500 12),(R Z5023 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1654,(R (R Z5571 u93 93) u127 127),Z1654,Z1654⟩,⟨(R u121 Z2547 121),(R Z6300 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7342,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5144 u84 84) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1923 u117 117),(R (R Z5699 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2732,Z6592,Z2732,Z2732⟩,⟨Z3803,Z7557,Z3803,Z3803⟩⟩,⟨⟨(R Z1070 u93 93),(R (R Z5265 u56 56) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,(R (R Z5792 u107 107) u117 117),Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R Z6940 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7752 u28 28) u99 99),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4383 u93 93),(R Z7760 u28 28),(R u1 Z12 1)⟩,⟨Z1076,(R Z5273 u117 117),Z1076,Z1076⟩,⟨Z2151,(R Z5797 u107 107),Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z6953,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4927,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R Z5384 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2334,Z6031,Z2334,Z2334⟩,⟨Z3373,Z7123,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z550 12),Z5029,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1659,(R (R Z5580 u93 93) u127 127),Z1659,Z1659⟩,⟨Z2576,(R Z6316 u80 80),Z2576,Z2576⟩,⟨Z3615,(R Z7407 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R Z5149 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z5710,Z1928,Z1928⟩,⟨Z2744,(R Z6622 u98 98),Z2744,Z2744⟩,⟨Z3823,Z7562,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4519 u107 107),(R Z7780 u99 99),(R u65 Z33 65)⟩,⟨Z1108,(R Z5299 u117 117),Z1108,Z1108⟩,⟨Z2207,Z5817,Z2207,Z2207⟩,⟨Z3120,Z6980,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1375 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2370,Z6106,Z2370,Z2370⟩,⟨Z3441,(R Z7150 u98 98),Z3441,Z3441⟩⟩,⟨⟨(R Z649 u93 93),(R Z5050 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1734,Z5606,Z1734,Z1734⟩,⟨Z2620,Z6386,Z2620,Z2620⟩,⟨Z3663,(R (R Z7464 u80 80) u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),Z5732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z6680,Z2842,Z2842⟩,⟨Z3866,(R Z7596 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4619 u107 107) u127 127),(R Z7823 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2251 12),(R (R Z5840 u56 56) u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3199 126),(R Z7015 u98 98),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4990 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5529 u56 56) u93 93) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2451 u127 127),(R Z6174 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3508,(R Z7217 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5069 u84 84) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1824,(R (R Z5640 u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2665 u99 99),Z6460,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3733,Z7510,Z3733,Z3733⟩⟩,⟨⟨(R Z915 u90 90),(R Z5201 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2045,(R Z5752 u127 127),Z2045,Z2045⟩,⟨(R u57 Z2945 57),Z6885,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4068 u93 93),(R Z7688 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4905 u84 84) u90 90),Z267,Z267⟩,⟨Z1177,(R Z5366 u90 90),Z1177,Z1177⟩,⟨(R Z2289 u107 107),(R (R Z5866 u56 56) u120 120),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3306 126),Z7083,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5012 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5557 u93 93) u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6260,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3563,Z7262,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R Z5121 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1888,Z5670,Z1888,Z1888⟩,⟨Z2700,(R Z6554 u28 28),Z2700,Z2700⟩,⟨Z3776,(R Z7530 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5244 u56 56) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u57 Z2089 57),(R Z5773 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6904,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4223,(R (R Z7734 u28 28) u99 99),Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4393 u93 93),(R Z7765 u28 28),(R u1 Z16 1)⟩,⟨Z1088,(R Z5280 u107 107),Z1088,Z1088⟩,⟨Z2160,(R (R Z5801 u107 107) u127 127),Z2160,Z2160⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),Z4931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5390 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2345 u110 110),Z6048,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3384,(R (R Z7130 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z5034,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R u1 Z1674 1),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2584,(R Z6332 u80 80),Z2584,Z2584⟩,⟨Z3620,(R Z7439 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,(R Z5716 u127 127),Z1937,Z1937⟩,⟨(R u62 Z2780 62),(R Z6638 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,Z7566,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4543 u56 56) u120 120),Z7792,(R u1 Z41 1)⟩,⟨Z1118,(R (R Z5304 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2213,Z5821,Z2213,Z2213⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6988,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4968 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1388 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,Z6114,Z2407,Z2407⟩,⟨Z3447,Z7163,Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z5054 u56 56) u120 120),Z653,Z653⟩,⟨Z1770,(R Z5618 u107 107),Z1770,Z1770⟩,⟨Z2635,Z6404,Z2635,Z2635⟩,⟨Z3689,(R Z7479 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z873,(R Z5181 u84 84),Z873,Z873⟩,⟨(R u7 Z1995 7),Z5736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6694,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3875,Z7601,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4636 u117 117),(R Z7830 u99 99),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5346 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2255 12),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3204 126),Z7035,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4996,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R (R Z5538 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,Z6200,Z2459,Z2459⟩,⟨Z3521,Z7246,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5075 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1832,(R (R Z5649 u117 117) u127 127),Z1832,Z1832⟩,⟨Z2670,Z6476,Z2670,Z2670⟩,⟨Z3739,(R Z7515 u99 99),Z3739,Z3739⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5207 u90 90) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2057,(R Z5756 u107 107),Z2057,Z2057⟩,⟨(R u121 Z2949 121),Z6889,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4105 u117 117),(R Z7694 u28 28),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨Z287,(R Z4910 u84 84),Z287,Z287⟩,⟨Z1199,(R Z5371 u90 90),Z1199,Z1199⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3319,(R Z7087 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5016,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5561 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6276,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7298 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z761,(R Z5132 u84 84),Z761,Z761⟩,⟨Z1899,(R (R Z5684 u56 56) u120 120),Z1899,Z1899⟩,⟨(R Z2716 u84 84),(R Z6568 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3783,Z7535,Z3783,Z3783⟩⟩,⟨⟨Z1032,(R (R Z5255 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u57 Z2099 57),(R (R Z5780 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6916,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7739 u28 28),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R Z7769 u98 98) u99 99),(R u65 Z21 65)⟩,⟨(R Z1097 u30 30),(R (R Z5284 u107 107) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2186 u98 98),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6972 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4939 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2356 62),Z6066,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R Z7136 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z620,(R (R Z5039 u56 56) u120 120),Z620,Z620⟩,⟨Z1715,Z5591,Z1715,Z1715⟩,⟨Z2599,(R Z6340 u80 80),Z2599,Z2599⟩,⟨Z3641,(R (R Z7448 u28 28) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R (R Z5722 u56 56) u107 107) u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u62 Z2792 62),(R Z6652 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,Z7583,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4584,(R (R Z7800 u98 98) u99 99),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1126,(R (R Z5309 u117 117) u127 127),Z1126,Z1126⟩,⟨Z2243,(R (R Z5829 u56 56) u120 120),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4975 u93 93) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1392 91),(R Z5511 u93 93),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R Z6138 u98 98),Z2418,Z2418⟩,⟨Z3469,Z7168,Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z5060 u84 84),Z663,Z663⟩,⟨Z1789,Z5625,Z1789,Z1789⟩,⟨Z2646,(R Z6424 u99 99),Z2646,Z2646⟩,⟨Z3708,(R Z7486 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z882,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z882,Z882⟩,⟨(R u71 Z2012 71),Z5741,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6702,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3879,(R Z7633 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4683 u56 56) u120 120),Z7846,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5351 u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,(R Z5852 u127 127),Z2259,Z2259⟩,⟨Z3229,Z7048,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z431 65),(R Z5003 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,(R Z5543 u93 93),Z1557,Z1557⟩,⟨(R Z2475 u64 64),Z6226,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,(R Z7252 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5086 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1861,Z5653,Z1861,Z1861⟩,⟨Z2680,Z6500,Z2680,Z2680⟩,⟨Z3754,Z7521,Z3754,Z3754⟩⟩,⟨⟨(R u91 Z954 91),(R Z5225 u93 93),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2071,(R (R Z5760 u107 107) u127 127),Z2071,Z2071⟩,⟨(R u121 Z2953 121),(R Z6893 u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4123 u84 84),Z7699,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z291,(R Z4914 u84 84),Z291,Z291⟩,⟨(R Z1207 u56 56),(R Z5375 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2310,Z5898,Z2310,Z2310⟩,⟨Z3324,(R Z7097 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5020 u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1643,(R (R Z5565 u93 93) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6292,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z7336 u99 99),Z3593,Z3593⟩⟩,⟨⟨Z772,(R Z5140 u84 84),Z772,Z772⟩,⟨(R Z1920 u117 117),Z5693,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2723,Z6580,Z2723,Z2723⟩,⟨Z3789,(R Z7545 u98 98),Z3789,Z3789⟩⟩,⟨⟨Z1046,Z5261,Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6926,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4291 u90 90),(R (R Z7747 u28 28) u98 98),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4465 u127 127),(R Z7775 u98 98),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),Z5292,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2196,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2196,Z2196⟩,⟨Z3116,Z6976,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z331 71),(R Z4944 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1370 91),(R (R Z5404 u90 90) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 Z2364 62),Z6092,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3433,Z7141,Z3433,Z3433⟩⟩,⟨⟨Z629,(R (R Z5044 u56 56) u120 120),Z629,Z629⟩,⟨Z1724,Z5598,Z1724,Z1724⟩,⟨(R Z2611 u98 98),Z6368,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3647,(R (R Z7453 u80 80) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5168 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨Z2825,Z6668,Z2825,Z2825⟩,⟨Z3861,(R Z7591 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4595 u107 107),(R Z7810 u98 98),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,(R (R Z5835 u56 56) u120 120),Z2247,Z2247⟩,⟨(R u62 Z3191 62),Z7003,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z387,Z4983,Z387,Z387⟩,⟨Z1459,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1459,Z1459⟩,⟨Z2431,Z6162,Z2431,Z2431⟩,⟨Z3501,(R Z7200 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z683,(R Z5065 u84 84),Z683,Z683⟩,⟨Z1819,(R (R Z5635 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2661,Z6440,Z2661,Z2661⟩,⟨Z3715,Z7501,Z3715,Z3715⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5192 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5748 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z6709,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,(R Z7652 u98 98),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4721 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2279,(R (R Z5859 u117 117) u127 127),Z2279,Z2279⟩,⟨(R Z3234 u64 64),(R (R Z7072 u28 28) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z444 12),(R Z5008 u117 117),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1569,(R (R Z5550 u93 93) u127 127),Z1569,Z1569⟩,⟨Z2486,Z6244,Z2486,Z2486⟩,⟨Z3547,(R Z7257 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1865 u98 98) u99 99),(R Z5663 u107 107),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R Z2689 u56 56),Z6518,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3762,(R Z7525 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z971,(R Z5233 u93 93),Z971,Z971⟩,⟨(R Z2081 u120 120),Z5768,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2957 121),Z6897,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7703,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨Z295,(R Z4919 u84 84),Z295,Z295⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2319,Z5942,Z2319,Z2319⟩,⟨Z3333,Z7107,Z3333,Z3333⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5025 u107 107) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1655 u80 80),(R (R Z5573 u93 93) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2548 121),(R Z6304 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7344,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1924,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1924,Z1924⟩,⟨Z2735,Z6596,Z2735,Z2735⟩,⟨Z3805,Z7558,Z3805,Z3805⟩⟩,⟨⟨(R Z1072 u117 117),Z5266,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2138,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2138,Z2138⟩,⟨(R u57 Z3020 57),(R Z6941 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4308 u90 90),(R (R Z7753 u28 28) u99 99),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4385 u93 93) u107 107),(R Z7761 u28 28),(R u1 Z13 1)⟩,⟨Z1077,(R (R Z5274 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2154,(R (R Z5798 u107 107) u117 117),Z2154,Z2154⟩,⟨(R u121 Z3046 121),Z6955,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4928 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z6032,Z2336,Z2336⟩,⟨Z3375,Z7126,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z553 12),Z5030,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R (R Z6324 u80 80) u99 99),Z2579,Z2579⟩,⟨Z3616,(R (R Z7413 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1929,Z5712,Z1929,Z1929⟩,⟨Z2745,(R Z6628 u98 98),Z2745,Z2745⟩,⟨Z3824,Z7563,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4523,Z7787,(R (R u65 Z34 65) u67 67)⟩,⟨Z1109,(R (R Z5300 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2209,Z5818,Z2209,Z2209⟩,⟨Z3121,(R Z6982 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z337 7),(R Z4950 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1376 91),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3443,(R Z7153 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1735,(R Z5607 u127 127),Z1735,Z1735⟩,⟨Z2623,Z6394,Z2623,Z2623⟩,⟨Z3665,(R (R Z7465 u80 80) u98 98),Z3665,Z3665⟩⟩,⟨⟨Z859,(R Z5176 u84 84),Z859,Z859⟩,⟨(R u7 Z1990 7),Z5733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u56 56),Z6682,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z7597 u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4624,(R Z7824 u99 99),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2252 12),Z5841,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3200 126),(R Z7018 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4991,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R (R Z5533 u93 93) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6184,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3509,Z7218,Z3509,Z3509⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1826,(R Z5642 u127 127),Z1826,Z1826⟩,⟨Z2666,(R Z6464 u98 98),Z2666,Z2666⟩,⟨Z3735,(R Z7512 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2052,(R Z5753 u107 107),Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z6886 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4081,(R (R Z7689 u28 28) u98 98),Z4081,Z4081⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4907 u84 84) u93 93),Z268,Z268⟩,⟨Z1182,(R Z5368 u90 90),Z1182,Z1182⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7084,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z5013,Z459,Z459⟩,⟨Z1606,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1606,Z1606⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6264 u98 98),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3564,Z7263,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,(R Z5673 u107 107),Z1893,Z1893⟩,⟨Z2706,(R Z6555 u28 28),Z2706,Z2706⟩,⟨Z3778,(R Z7531 u98 98),Z3778,Z3778⟩⟩,⟨⟨(R (R Z996 u4 4) u28 28),Z5245,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u57 Z2093 57),Z5774,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4241 u56 56) u120 120),(R Z7736 u28 28),(R (R Z4241 u56 56) u120 120),(R (R Z4241 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4405 u93 93) u117 117),(R Z7766 u28 28),(R u1 Z17 1)⟩,⟨Z1089,(R (R Z5281 u107 107) u117 117),Z1089,Z1089⟩,⟨Z2161,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2161,Z2161⟩,⟨(R Z3092 u64 64),Z6962,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4933 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2346 u110 110),Z6052,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3385,(R Z7132 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z5035 u127 127),Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z6334 u80 80),Z2585,Z2585⟩,⟨Z3632,(R (R Z7444 u28 28) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z827 1),(R Z5155 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1942,(R Z5717 u107 107),Z1942,Z1942⟩,⟨(R u62 Z2781 62),(R Z6644 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R Z7568 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,Z7794,(R u1 Z42 1)⟩,⟨Z1123,(R Z5306 u127 127),Z1123,Z1123⟩,⟨Z2214,(R Z5822 u127 127),Z2214,Z2214⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6990,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4969 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1389 91),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2409,Z6120,Z2409,Z2409⟩,⟨Z3454,Z7164,Z3454,Z3454⟩⟩,⟨⟨Z654,(R (R (R Z5055 u56 56) u120 120) u127 127),Z654,Z654⟩,⟨Z1773,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1773,Z1773⟩,⟨Z2640,Z6408,Z2640,Z2640⟩,⟨Z3690,(R Z7480 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z875,(R (R Z5182 u84 84) u127 127),Z875,Z875⟩,⟨(R u7 Z1996 7),(R Z5737 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6695,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3876,Z7602,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4637 u56 56) u120 120),Z7841,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z5848 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z7036,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4997,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3524,(R Z7248 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5078 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1835,(R (R Z5650 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2674,Z6484,Z2674,Z2674⟩,⟨Z3741,Z7517,Z3741,Z3741⟩⟩,⟨⟨Z940,(R Z5222 u93 93),Z940,Z940⟩,⟨Z2061,(R (R Z5757 u107 107) u117 117),Z2061,Z2061⟩,⟨(R u121 Z2950 121),Z6890,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4109 u56 56) u120 120),(R Z7695 u28 28),(R (R Z4109 u56 56) u120 120),(R (R Z4109 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z288,(R Z4911 u84 84),Z288,Z288⟩,⟨Z1203,(R (R Z5372 u90 90) u127 127),Z1203,Z1203⟩,⟨(R Z2294 u76 76),(R (R Z5871 u117 117) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3320,(R Z7088 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5017 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5562 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6280,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z7302 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1902,Z5687,Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6570 u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3784,Z7536,Z3784,Z3784⟩⟩,⟨⟨Z1038,(R Z5257 u127 127),Z1038,Z1038⟩,⟨(R u121 Z2115 121),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6920,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4263 u90 90),(R (R (R Z7741 u28 28) u98 98) u99 99),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4416 u93 93),(R Z7771 u98 98),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),Z5285,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z5809 u107 107),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3106,Z6973,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z325 71),(R Z4941 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6068,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,(R Z7137 u98 98),Z3425,Z3425⟩⟩,⟨⟨Z621,Z5040,Z621,Z621⟩,⟨Z1718,Z5592,Z1718,Z1718⟩,⟨(R Z2607 u98 98),(R Z6342 u80 80),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3642,(R (R Z7449 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5163 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1974 u110 110),(R Z5723 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2815 126),Z6656,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z7588 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4585 u127 127),(R (R Z7801 u98 98) u99 99),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1127,(R (R Z5310 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2244,(R Z5831 u127 127),Z2244,Z2244⟩,⟨(R u62 Z3181 62),(R Z6999 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u91 Z1393 91),(R (R Z5512 u93 93) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,Z6150,Z2420,Z2420⟩,⟨Z3472,Z7169,Z3472,Z3472⟩⟩,⟨⟨(R Z675 u30 30),(R Z5062 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1790,(R (R Z5629 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2652,Z6428,Z2652,Z2652⟩,⟨Z3710,(R Z7491 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z884,(R (R (R Z5189 u84 84) u117 117) u127 127),Z884,Z884⟩,⟨(R u71 Z2013 71),(R Z5742 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z6704,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3880,Z7639,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4691 u127 127),Z7848,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5352 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2260 12),(R (R Z5854 u56 56) u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3231,(R Z7058 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z436,Z5004,Z436,Z436⟩,⟨Z1562,(R Z5546 u93 93),Z1562,Z1562⟩,⟨(R Z2477 u64 64),Z6232,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3534,(R Z7253 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u68 Z1862 68),Z5655,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,(R Z6508 u99 99),Z2681,Z2681⟩,⟨Z3756,(R Z7522 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u91 Z958 91),(R Z5227 u93 93),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2074,Z5762,Z2074,Z2074⟩,⟨(R u121 Z2954 121),(R Z6894 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4124 u84 84),Z7700,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z292,(R Z4915 u84 84),Z292,Z292⟩,⟨Z1210,(R Z5376 u90 90),Z1210,Z1210⟩,⟨Z2313,Z5906,Z2313,Z2313⟩,⟨Z3326,Z7098,Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z5021 u107 107),Z493,Z493⟩,⟨Z1650,(R (R Z5568 u93 93) u117 117),Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R Z6294 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩,⟨⟨Z773,(R Z5141 u84 84),Z773,Z773⟩,⟨(R Z1921 u117 117),(R (R Z5695 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2729,Z6584,Z2729,Z2729⟩,⟨Z3799,(R Z7548 u99 99),Z3799,Z3799⟩⟩,⟨⟨Z1047,Z5262,Z1047,Z1047⟩,⟨(R u121 Z2128 121),(R Z5789 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6936 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R Z7750 u28 28) u99 99),(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4471,(R Z7777 u99 99),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5295 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2198,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2198,Z2198⟩,⟨Z3117,Z6977,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z332 71),(R Z4945 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2365 62),Z6094,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩,⟨⟨Z632,Z5045,Z632,Z632⟩,⟨Z1726,Z5601,Z1726,Z1726⟩,⟨(R Z2612 u98 98),(R Z6372 u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3649,(R Z7456 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z5728 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z6672,Z2836,Z2836⟩,⟨Z3862,(R Z7592 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4599 u107 107),(R Z7813 u98 98),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7005,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4985,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R Z5519 u93 93),Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),Z6164,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3503,(R Z7205 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5066 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1820,Z5636,Z1820,Z1820⟩,⟨(R Z2662 u99 99),Z6444,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3716,(R Z7502 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5195 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2024 u99 99),(R (R Z5749 u117 117) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2942 57),Z6710,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3885,(R Z7653 u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4723 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5363 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R (R Z5860 u56 56) u120 120),Z2280,Z2280⟩,⟨(R Z3235 u64 64),(R Z7073 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z446,(R (R Z5009 u56 56) u120 120),Z446,Z446⟩,⟨(R Z1574 u27 27),(R (R Z5551 u93 93) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2497,Z6248,Z2497,Z2497⟩,⟨Z3548,(R Z7258 u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R Z2691 u56 56),Z6524,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3763,(R Z7526 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z974,(R (R Z5234 u93 93) u127 127),Z974,Z974⟩,⟨(R Z2082 u120 120),Z5769,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2958 121),Z6898,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4199 u93 93),Z7725,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨Z296,(R Z4921 u90 90),Z296,Z296⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5380 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2320,Z5950,Z2320,Z2320⟩,⟨Z3337,Z7112,Z3337,Z3337⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1656 u80 80),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2556 u117 117),(R Z6308 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3611,(R Z7357 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u12 Z777 12),(R Z5146 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1925,(R (R Z5705 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2738,Z6600,Z2738,Z2738⟩,⟨Z3806,Z7559,Z3806,Z3806⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5267 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2143,(R Z5794 u107 107),Z2143,Z2143⟩,⟨(R u57 Z3021 57),Z6948,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4311 u90 90) u127 127),(R Z7754 u28 28),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4387 u93 93) u107 107),(R Z7763 u28 28),(R u1 Z14 1)⟩,⟨Z1079,(R Z5277 u107 107),Z1079,Z1079⟩,⟨Z2157,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2157,Z2157⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6957,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4929,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2342 u110 110),Z6040,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3380,(R Z7128 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z559 12),Z5031,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1666 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,(R Z6328 u80 80),Z2581,Z2581⟩,⟨Z3618,(R Z7428 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z819 1),(R Z5151 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1931,(R Z5713 u117 117),Z1931,Z1931⟩,⟨Z2772,(R Z6632 u99 99),Z2772,Z2772⟩,⟨Z3825,Z7564,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,Z4524,Z7789,Z35⟩,⟨Z1112,Z5301,Z1112,Z1112⟩,⟨Z2210,(R Z5819 u117 117),Z2210,Z2210⟩,⟨Z3123,Z6983,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4951 u90 90) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1377 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2402,(R Z6110 u80 80),Z2402,Z2402⟩,⟨Z3445,(R Z7156 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),(R Z5052 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1736,(R (R Z5614 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2632,Z6397,Z2632,Z2632⟩,⟨Z3666,(R (R Z7470 u80 80) u99 99),Z3666,Z3666⟩⟩,⟨⟨Z864,(R (R Z5177 u84 84) u127 127),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z5734 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u56 56),Z6688,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3873,(R Z7598 u99 99),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4627,(R Z7825 u99 99),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u7 Z1145 7),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,(R (R Z5844 u56 56) u120 120),Z2253,Z2253⟩,⟨(R u126 Z3201 126),(R Z7019 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4993 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R Z5534 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6188,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3512,Z7237,Z3512,Z3512⟩⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨Z1829,(R (R Z5644 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2668,(R Z6468 u99 99),Z2668,Z2668⟩,⟨Z3737,Z7513,Z3737,Z3737⟩⟩,⟨⟨Z917,(R (R (R Z5205 u56 56) u90 90) u120 120),Z917,Z917⟩,⟨(R Z2053 u56 56),(R Z5754 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2947 57),Z6887,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4083,(R Z7692 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z269,(R Z4908 u84 84),Z269,Z269⟩,⟨Z1187,(R (R Z5369 u90 90) u117 117),Z1187,Z1187⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5868 u127 127),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3317,(R Z7085 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨Z1614,(R Z5559 u93 93),Z1614,Z1614⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6268 u99 99),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3566,Z7290,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R Z5127 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6556 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z7532 u99 99),Z3780,Z3780⟩⟩,⟨⟨Z1023,(R Z5249 u107 107),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R (R Z5776 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6908,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4243 u56 56) u120 120),(R Z7737 u28 28),(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4408 u93 93) u117 117),(R Z7767 u28 28),(R u1 Z18 1)⟩,⟨Z1092,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1092,Z1092⟩,⟨Z2162,(R Z5805 u107 107),Z2162,Z2162⟩,⟨(R (R Z3093 u28 28) u64 64),Z6965,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4935,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),Z6056,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z7133 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z609,Z5036,Z609,Z609⟩,⟨(R u65 Z1704 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2586,(R Z6335 u80 80),Z2586,Z2586⟩,⟨Z3633,(R (R (R Z7445 u28 28) u80 80) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5156 u84 84) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1954,(R Z5718 u107 107),Z1954,Z1954⟩,⟨(R u62 Z2789 62),(R Z6646 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3837,(R Z7578 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4559,(R (R Z7798 u98 98) u99 99),(R u1 Z43 1)⟩,⟨Z1124,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1124,Z1124⟩,⟨Z2215,(R (R Z5825 u56 56) u120 120),Z2215,Z2215⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6991,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4971 u93 93),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u91 Z1390 91),(R (R Z5417 u90 90) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z6124,Z2411,Z2411⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩,⟨⟨Z656,(R (R Z5057 u84 84) u90 90),Z656,Z656⟩,⟨Z1787,(R Z5623 u107 107),Z1787,Z1787⟩,⟨Z2643,Z6416,Z2643,Z2643⟩,⟨Z3691,(R Z7481 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z877,(R (R (R Z5184 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨(R u7 Z1997 7),(R Z5739 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6698,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3877,Z7603,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z194,Z4644,Z7842,Z194⟩,⟨(R u71 Z1158 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2257 12),(R (R Z5850 u56 56) u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3208 126),Z7039,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4999 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5540 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2463,Z6218,Z2463,Z2463⟩,⟨Z3528,(R (R Z7249 u28 28) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5081 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1839,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1839,Z1839⟩,⟨Z2675,Z6488,Z2675,Z2675⟩,⟨Z3742,Z7518,Z3742,Z3742⟩⟩,⟨⟨(R Z942 u27 27),(R Z5223 u93 93),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2067,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2951 121),(R Z6891 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4111 u56 56) u120 120),(R Z7697 u98 98),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4912 u84 84) u107 107),Z289,Z289⟩,⟨(R Z1205 u56 56),(R (R Z5373 u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2295,Z2295⟩,⟨Z3321,Z7090,Z3321,Z3321⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5018 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1634,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1634,Z1634⟩,⟨(R u57 Z2515 57),Z6284,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z770 12),(R Z5138 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1908,(R (R Z5690 u56 56) u120 120),Z1908,Z1908⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6572 u98 98),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3786,Z7537,Z3786,Z3786⟩⟩,⟨⟨Z1041,Z5258,Z1041,Z1041⟩,⟨(R u121 Z2117 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4279 u90 90) u107 107),(R (R Z7745 u28 28) u98 98),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4459 u56 56) u120 120),(R Z7772 u98 98),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),(R Z5288 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z5810 u107 107) u127 127),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3107,(R Z6974 u98 98),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),(R Z4942 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1368 91),(R (R Z5402 u90 90) u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2360 62),(R Z6076 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R Z7138 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z623,(R Z5041 u127 127),Z623,Z623⟩,⟨Z1720,(R (R Z5595 u56 56) u120 120),Z1720,Z1720⟩,⟨Z2608,(R Z6348 u80 80),Z2608,Z2608⟩,⟨Z3644,(R (R Z7450 u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z5724 u107 107) u127 127),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u126 Z2816 126),Z6660,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R (R Z7589 u28 28) u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4589 u107 107),(R Z7808 u98 98),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1128,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1128,Z1128⟩,⟨Z2245,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2245,Z2245⟩,⟨(R u62 Z3182 62),(R Z7001 u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4980,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u91 Z1427 91),(R Z5513 u93 93),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2423,Z6152,Z2423,Z2423⟩,⟨Z3498,Z7170,Z3498,Z3498⟩⟩,⟨⟨(R Z677 u30 30),(R Z5063 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1791,(R Z5631 u127 127),Z1791,Z1791⟩,⟨Z2657,Z6432,Z2657,Z2657⟩,⟨Z3712,Z7492,Z3712,Z3712⟩⟩,⟨⟨Z897,(R (R (R Z5190 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨(R u71 Z2018 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6705,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,Z7641,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4699 u56 56) u120 120),Z7849,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5353 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2261 12),(R Z5856 u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3232 u64 64),Z7059,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,Z5005,Z440,Z440⟩,⟨Z1563,(R (R Z5547 u93 93) u117 117),Z1563,Z1563⟩,⟨(R Z2480 u64 64),(R Z6236 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3545,(R Z7254 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5105 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u68 Z1863 68),Z5656,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2682,Z6512,Z2682,Z2682⟩,⟨Z3759,(R (R Z7523 u28 28) u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z5231 u93 93) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2077 u120 120),(R (R Z5765 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2955 121),Z6895,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4143 u84 84),Z7701,(R Z4143 u84 84),(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4917 u84 84) u117 117),Z293,Z293⟩,⟨Z1222,(R Z5377 u90 90),Z1222,Z1222⟩,⟨Z2316,Z5918,Z2316,Z2316⟩,⟨Z3327,Z7102,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z497 12),(R Z5022 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1653 u80 80),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2542 121),(R Z6296 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z7339,Z3595,Z3595⟩⟩,⟨⟨Z774,(R Z5142 u84 84),Z774,Z774⟩,⟨(R Z1922 u117 117),Z5696,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2731,Z6586,Z2731,Z2731⟩,⟨Z3801,(R Z7551 u99 99),Z3801,Z3801⟩⟩,⟨⟨Z1049,(R Z5264 u117 117),Z1049,Z1049⟩,⟨(R Z2131 u107 107),(R Z5790 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6937 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z7751 u28 28) u99 99),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4475,(R Z7778 u99 99),(R u65 Z31 65)⟩,⟨Z1105,Z5296,Z1105,Z1105⟩,⟨Z2200,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2200,Z2200⟩,⟨Z3118,Z6978,Z3118,Z3118⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4946 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1373 91),(R Z5406 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2367 62),Z6100,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,Z7144,Z3437,Z3437⟩⟩,⟨⟨(R Z646 u93 93),(R Z5047 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1729,Z5602,Z1729,Z1729⟩,⟨Z2613,Z6380,Z2613,Z2613⟩,⟨Z3651,(R Z7457 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z6674,Z2839,Z2839⟩,⟨Z3863,(R Z7593 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4607 u107 107) u117 117),(R Z7815 u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2249 12),(R Z5837 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3195 126),Z7007,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4987 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1464,(R (R Z5520 u93 93) u127 127),Z1464,Z1464⟩,⟨(R Z2449 u107 107),Z6168,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,Z7206,Z3505,Z3505⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5067 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1821,(R Z5637 u127 127),Z1821,Z1821⟩,⟨(R Z2663 u99 99),Z6448,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3719,Z7503,Z3719,Z3719⟩⟩,⟨⟨(R Z913 u84 84),(R Z5197 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2030,(R (R Z5750 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2943 57),Z6712,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3886,Z7655,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2282,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2282,Z2282⟩,⟨(R u126 Z3302 126),(R Z7077 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z452 12),Z5010,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1584 91),(R (R Z5552 u93 93) u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2501 u110 110),Z6252,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3550,Z7260,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5113 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨Z2694,Z6526,Z2694,Z2694⟩,⟨Z3764,(R Z7527 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z977,Z5237,Z977,Z977⟩,⟨Z2083,(R (R Z5771 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6899,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4215,Z7729,Z4215,Z4215⟩⟩⟩,⟨⟨⟨Z297,Z4924,Z297,Z297⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5381 u90 90) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2321,Z6029,Z2321,Z2321⟩,⟨Z3341,Z7113,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5027 u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1657 u80 80),(R (R Z5577 u93 93) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2560,(R (R Z6310 u28 28) u80 80),Z2560,Z2560⟩,⟨Z3613,Z7368,Z3613,Z3613⟩⟩,⟨⟨Z782,(R (R Z5147 u84 84) u127 127),Z782,Z782⟩,⟨Z1926,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1926,Z1926⟩,⟨Z2740,(R Z6614 u98 98),Z2740,Z2740⟩,⟨Z3809,Z7560,Z3809,Z3809⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5270,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2145,(R (R Z5795 u107 107) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3029 57),(R Z6949 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4375 u93 93),(R Z7755 u28 28),(R Z4375 u93 93),(R Z4375 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29432 ok29432)
