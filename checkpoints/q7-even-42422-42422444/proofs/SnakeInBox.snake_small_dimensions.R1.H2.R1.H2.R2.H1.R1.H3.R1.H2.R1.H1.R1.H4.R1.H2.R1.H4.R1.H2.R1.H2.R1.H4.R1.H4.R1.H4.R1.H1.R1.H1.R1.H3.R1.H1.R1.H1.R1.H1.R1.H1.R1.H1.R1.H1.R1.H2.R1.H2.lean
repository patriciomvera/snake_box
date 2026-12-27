import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s16200 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7305658325498614562824) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 101166881570864) (lf 11879620745) (lf 11879620745)) (lf 120410617757850) (lf 774704900767711256)) (node (node (lf 42334217805837) (lf 6272586616372495335436) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 118754235842640) (lf 1466531) (lf 1466531)) (lf 1679533) (lf 1117019161894895644)) (node (node (lf 117108525670533) (lf 999900282278887444) (lf 117108525670533) (lf 117108525670533)) (lf 117111747322053) (lf 3326217) (lf 136354877718582)) (node (node (lf 12819112095) (lf 882806692772347936) (lf 12819112095) (lf 12819112095)) (lf 981896882577490058) (lf 3457387) (lf 1144050660230021222))) (node (node (node (lf 1335443) (lf 882806691161735176) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 104465953521726) (lf 26941055131685) (lf 26941055131685)) (lf 1144036915530023070) (lf 125357210992664)) (node (node (lf 1302673) (lf 765688909446594572) (lf 1302673) (lf 1302673)) (lf 12819194011) (lf 1080995317645164718) (lf 131952938975276)) (node (node (lf 13745439023113) (lf 7969714098252183502870) (lf 13745439023113) (lf 13745439023113)) (lf 98531217785703672605851654) (lf 3277083) (lf 1144039662563606592)) (node (node (lf 123705863954589) (lf 8781541979780278698016) (lf 123705863954589) (lf 123705863954589)) (lf 7449731147) (lf 3506559) (lf 5903588682303826657288))) (node (node (node (lf 13221568645) (lf 8191237149027105013768) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 122058139566174) (lf 4228243499) (lf 4228243499)) (lf 15369543845) (lf 125359358738456)) (node (node (lf 3288473613) (lf 5682272796012252938260) (lf 3288473613) (lf 3288473613)) (lf 17114325151) (lf 1859763) (lf 13691682892)) (node (node (lf 120407060603027) (lf 882787995705966614) (lf 120407060603027) (lf 120407060603027)) (lf 44535120453641) (lf 3178801) (lf 123158993305676)) (node (node (lf 15235063971) (lf 7305793448880598712356) (lf 15235063971) (lf 15235063971)) (lf 14295916739) (lf 94567328989228) (lf 666607518621007880))) (node (node (node (lf 9739988966106397196292) (lf 5682263784414951669772) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62126769446957) (lf 999906876395864132) (lf 62126769446957) (lf 62126769446957)) (lf 1108016365720846534) (lf 1026926278626246684)) (node (node (lf 1543675923) (lf 828750302298767380) (lf 1543675923) (lf 1543675923)) (lf 13356277955) (lf 210015244632126) (lf 17047126142)) (node (node (lf 87971467575444) (lf 882790196339834906) (lf 87971467575444) (lf 87971467575444)) (lf 119310502125705) (lf 3473755) (lf 16644833376)) (node (node (lf 125906229436549) (lf 8191246172719034187814) (lf 125906229436549) (lf 125906229436549)) (lf 136904298930389) (lf 136352327884864) (lf 7305604282303086018568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 747672311913824264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 882802289357127728) (lf 96768164659336) (lf 96768164659336)) (lf 105785658228184424664121374) (lf 1035913683047514136)) (node (node (lf 95118293082253) (lf 693631313797922828) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973625493) (lf 1071978764487688286) (lf 101716973625493) (lf 101716973625493)) (lf 69826572574827) (lf 918833291573428268)) (node (node (lf 954848892909928580) (lf 882786897804951572) (lf 954848892909928580) (lf 954848892909928580)) (lf 117111478853765) (lf 3260685) (lf 1026932878112030784)) (node (node (lf 14966579355) (lf 101165808025632) (lf 14966579355) (lf 14966579355)) (lf 44535388921869) (lf 3408241) (lf 81373255860236))) (node (node (node (lf 1089541) (lf 999900281473581064) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 999906881764573252) (lf 97318390292645) (lf 97318390292645)) (lf 1585320401054597152) (lf 1008916274136809496)) (node (node (lf 1433739) (lf 891813890684928012) (lf 1433739) (lf 1433739)) (lf 12752076954) (lf 1974385) (lf 136350985437228)) (node (node (lf 48929945346057) (lf 6493992586751244533782) (lf 48929945346057) (lf 48929945346057)) (lf 127007486189767) (lf 3277089) (lf 131954818023496)) (node (node (lf 123708011454609) (lf 999887084515360800) (lf 123708011454609) (lf 123708011454609)) (lf 13893198023) (lf 9328574488) (lf 6493884492663606050824))) (node (node (node (lf 11074183301) (lf 7969885227341442498568) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 891817185193279550) (lf 11879702695) (lf 11879702695)) (lf 61029942616103) (lf 16644866072)) (node (node (lf 5435957257) (lf 8191029990041315360788) (lf 5435957257) (lf 5435957257)) (lf 175926223028272) (lf 16712130791) (lf 15302557876)) (node (node (lf 8043492070650799079562) (lf 891795196571336726) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 48933703852101) (lf 3309887) (lf 1144050658485190732)) (node (node (lf 12013887651) (lf 8191246171619522560036) (lf 12013887651) (lf 12013887651)) (lf 981901281160872082) (lf 1474695) (lf 828744803935240200))) (node (node (node (lf 13490069641) (lf 7231790286609372577804) (lf 13490069641) (lf 13490069641)) (node (lf 12953460911) (lf 972886377069412422) (lf 12953460911) (lf 12953460911)) (lf 1108016365720617126) (lf 1117002669220233244)) (node (node (lf 12013707411) (lf 7453205263087864905748) (lf 12013707411) (lf 12013707411)) (lf 13624729795) (lf 140204243271902) (lf 15302295658)) (node (node (lf 1302559) (lf 738678306798600224) (lf 1302559) (lf 1302559)) (lf 972888033719779464) (lf 3408225) (lf 2031844)) (node (node (lf 10847144907794593103878) (lf 1071947978161913894) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 136354476007636) (lf 1008916276754251848) (lf 7231844327605877866504)))) (node (node (node (node (lf 1335429) (lf 7453250292487068925960) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 891809490222497840) (lf 1400875) (lf 1400875)) (lf 140202833862863) (lf 981879282806915096)) (node (node (lf 7527046280383705464964) (lf 7231844329804901122060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 101167217803412) (lf 132507192058063) (lf 136350985011244)) (node (node (lf 1237015) (lf 81370840432660) (lf 1237015) (lf 1237015)) (lf 125908377182341) (lf 3244303) (lf 15302393920)) (node (node (lf 1318945) (lf 882793493264105504) (lf 1318945) (lf 1318945)) (lf 13758980293) (lf 3449251) (lf 12349390886))) (node (node (node (lf 1409392645) (lf 7305766411889671651336) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 999907981276201030) (lf 11879686309) (lf 11879686309)) (lf 123709958062240) (lf 1008918473160097816)) (node (node (lf 1695879) (lf 7305793435686459179020) (lf 1695879) (lf 1695879)) (lf 11732696719620923834398) (lf 1657386792662138960) (lf 900825490670551104)) (node (node (lf 48930482233353) (lf 882806692101259286) (lf 48930482233353) (lf 48930482233353)) (lf 1035941177416278150) (lf 3162407) (lf 1035937872572366920)) (node (node (lf 1008911880453079184) (lf 972865487422292000) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 16040714439) (lf 1105944) (lf 630578719991365640))) (node (node (node (lf 188423) (lf 909801896888844296) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 891820483728162884) (lf 12819226795) (lf 12819226795)) (lf 1612349146718330918) (lf 7084324429206577840156)) (node (node (lf 9731940489) (lf 7010456383720266088468) (lf 9731940489) (lf 9731940489)) (lf 106115691323553) (lf 16712122584) (lf 139652205281406)) (node (node (lf 15944730714125) (lf 6272613645666841002010) (lf 15944730714125) (lf 15944730714125)) (lf 48933166948361) (lf 3506497) (lf 136354475966560)) (node (node (lf 12148056227) (lf 999889284209819684) (lf 12148056227) (lf 12148056227)) (lf 119311307415701) (lf 123157383045216) (lf 7969669054559328321544))) (node (node (node (lf 221195) (lf 666609717644263436) (lf 221195) (lf 221195)) (node (lf 12953460881) (lf 8191327255104513048646) (lf 12953460881) (lf 12953460881)) (lf 61030076604459) (lf 16644276252)) (node (node (lf 12013756563) (lf 6272631656766815633428) (lf 12013756563) (lf 12013756563)) (lf 15235375299) (lf 3162371) (lf 139654621200510)) (node (node (lf 2080595991) (lf 8191102054232423186464) (lf 2080595991) (lf 2080595991)) (lf 58829979623499) (lf 3539297) (lf 16644964464)) (node (node (lf 1035923583015338118) (lf 828759099868315690) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 52232909840411) (lf 1867911) (lf 8191075019440519381000)))) (node (node (node (node (lf 1335431) (lf 7453277314084833198088) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 882809992917844030) (lf 11611234467) (lf 11611234467)) (lf 1144037465621479630) (lf 14228553752)) (node (node (lf 647199) (lf 720652913172807692) (lf 647199) (lf 647199)) (lf 16711622837) (lf 140203773452495) (lf 112161729380396)) (node (node (lf 86871553228934) (lf 828750302432985110) (lf 86871553228934) (lf 86871553228934)) (lf 8412670170696942895236) (lf 3227927) (lf 8486511185782886891584)) (node (node (lf 53330676293657) (lf 891800692518862880) (lf 53330676293657) (lf 53330676293657)) (lf 5436465223) (lf 3359103) (lf 14496366680))) (node (node (node (lf 4630814725) (lf 7305793433487435923464) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 118759604551760) (lf 3288719399) (lf 3288719399)) (lf 15369789603) (lf 15033171992)) (node (node (lf 7600842271574581133446) (lf 8191246158425383026700) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 17114341567) (lf 2023651) (lf 13423247432)) (node (node (lf 85232590831888008332066826) (lf 999900282413105174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 57729259987013) (lf 3309863) (lf 9372026963314640552008)) (node (node (lf 2886000675) (lf 828759099465662500) (lf 2886000675) (lf 2886000675)) (lf 62128917192781) (lf 98966516621340) (lf 7231790284410349322248))) (node (node (node (lf 1237127) (lf 74773770665992) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 972885277557784644) (lf 16040583343) (lf 16040583343)) (lf 135805726941383) (lf 774704904928591900)) (node (node (lf 11879456905) (lf 693635711844433940) (lf 11879456905) (lf 11879456905)) (lf 106115221553312) (lf 16711876792) (lf 15436513382)) (node (node (lf 88521223397517) (lf 720660608143589402) (lf 88521223397517) (lf 88521223397517)) (lf 57729796874249) (lf 3211591) (lf 139654621462654)) (node (node (lf 15369347237) (lf 882796791798988838) (lf 15369347237) (lf 15369347237)) (lf 118761551593620) (lf 123154362794038) (lf 6125012661583527231496))) (node (node (node (lf 1269899) (lf 828744804203675660) (lf 1269899) (lf 1269899)) (node (lf 8855301943827497320592) (lf 999910174259544138) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1974477) (lf 1117015863359963164)) (node (node (lf 99516339626131) (lf 855785094202769428) (lf 99516339626131) (lf 99516339626131)) (lf 117111478853827) (lf 3482023) (lf 15033172022)) (node (node (lf 6375596055) (lf 792721500716531744) (lf 6375596055) (lf 6375596055)) (lf 120410282221763) (lf 3228009) (lf 136354878750822)) (node (node (lf 12416589991) (lf 882798992432857130) (lf 12416589991) (lf 12416589991)) (lf 122610245001371) (lf 2031627) (lf 8191093033839028895752))))) (node (node (node (node (node (lf 286725) (lf 7453232278088559411208) (lf 286725) (lf 286725)) (node (lf 12416491657) (lf 101166881767472) (lf 12416491657) (lf 12416491657)) (lf 1826911) (lf 116558701756440)) (node (node (lf 80999653353768227677749252) (lf 7010456379322219577356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 122052770775120) (lf 1466515) (lf 1466515)) (lf 131956697825452) (lf 136349911695388)) (node (node (lf 117110136348821) (lf 101165002719252) (lf 117110136348821) (lf 117110136348821)) (lf 125907840344261) (lf 3178765) (lf 16643866678)) (node (node (lf 14966595743) (lf 891813892027105312) (lf 14966595743) (lf 14966595743)) (lf 981897982089117834) (lf 3539307) (lf 136355548889194))) (node (node (node (lf 1597587) (lf 891813890416492552) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 891820490707484740) (lf 26941055131661) (lf 26941055131661)) (lf 1843297) (lf 1035933474257109016)) (node (node (lf 1433745) (lf 828759097855049740) (lf 1433745) (lf 1433745)) (lf 12013887643) (lf 1144046262788145326) (lf 1117012565898772524)) (node (node (lf 48929945346069) (lf 8191075027137100775446) (lf 48929945346069) (lf 48929945346069)) (lf 12027736546106338197510) (lf 3293467) (lf 1117019164310814784)) (node (node (lf 106113677893777) (lf 909815091028377632) (lf 106113677893777) (lf 106113677893777)) (lf 6375989319) (lf 3539327) (lf 6051162634893771505672))) (node (node (node (lf 10000375941) (lf 882780300735184904) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 130854232637544) (lf 4228243495) (lf 4228243495)) (lf 125909249589412) (lf 1035951066443415576)) (node (node (lf 5435957261) (lf 6272568606372032331796) (lf 5435957261) (lf 5435957261)) (lf 1144019871287591070) (lf 1728691) (lf 1080976072835465292)) (node (node (lf 14698127515) (lf 882787997316579350) (lf 14698127515) (lf 14698127515)) (lf 57730333745223) (lf 3211569) (lf 15302492236)) (node (node (lf 11476983971) (lf 882795692287361060) (lf 11476983971) (lf 11476983971)) (lf 14295916691) (lf 105565197000768) (lf 6124994647185017716744))) (node (node (node (lf 79791760533807327459983364) (lf 5903624713299868942348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215908654132681342992) (lf 909835981749305414) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1108016365720846502) (lf 8486367050803601473564)) (node (node (lf 1812127763) (lf 7010483405318030360596) (lf 1812127763) (lf 1812127763)) (lf 13624713411) (lf 210015244501054) (lf 136354073051226)) (node (node (lf 87971467575436) (lf 84669375315994) (lf 87971467575436) (lf 87971467575436)) (lf 119310502109321) (lf 3490139) (lf 139653010145376)) (node (node (lf 8412526040113556504708) (lf 8781559997477323096102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 136903762026697) (lf 918844284475113544) (lf 693629114774667272)))) (node (node (node (node (lf 1106053) (lf 8781397851398063046664) (lf 1106053) (lf 1106053)) (node (lf 101166211170440) (lf 882802290967740464) (lf 101166211170440) (lf 101166211170440)) (lf 123710025195727) (lf 136349911056408)) (node (node (lf 112710479126669) (lf 693631315408535564) (lf 112710479126669) (lf 112710479126669)) (lf 101167217918116) (lf 69826572574823) (lf 116560313548844)) (node (node (lf 954862087519248530) (lf 891794095449096212) (lf 954862087519248530) (lf 954862087519248530)) (lf 125907571875973) (lf 3293453) (lf 1117004870659440704)) (node (node (lf 12819095703) (lf 1071957877122252832) (lf 12819095703) (lf 12819095703)) (lf 42336231399437) (lf 3457393) (lf 87970325725196))) (node (node (node (lf 872488965) (lf 101164197412872) (lf 872488965) (lf 872488965)) (node (lf 11879686315) (lf 107764488405060) (lf 11879686315) (lf 11879686315)) (lf 123710025179297) (lf 125357747929112)) (node (node (lf 1695883) (lf 909828289194442764) (lf 1695883) (lf 1695883)) (lf 11946770586) (lf 62129856913489) (lf 1144050656337707052)) (node (node (lf 18143619751945) (lf 8191102048734865047574) (lf 18143619751945) (lf 18143619751945)) (lf 127007486173379) (lf 3293473) (lf 16644636744)) (node (node (lf 864779649745649808) (lf 87967910199328) (lf 864779649745649808) (lf 864779649745649808)) (lf 14966972619) (lf 105562444922904) (lf 7231754255613330292744))) (node (node (node (lf 13221666949) (lf 8191246156226359771144) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 891817186803892286) (lf 12819243183) (lf 12819243183)) (lf 57731273252903) (lf 136354877718552)) (node (node (lf 3288604689) (lf 675621314945531924) (lf 3288604689) (lf 3288604689)) (lf 175926223028256) (lf 17114783975) (lf 126458065748070)) (node (node (lf 1286173) (lf 909809593470238742) (lf 1286173) (lf 1286173)) (lf 57729796874309) (lf 3350935) (lf 1867988)) (node (node (lf 15235113123) (lf 891802893152731172) (lf 15235113123) (lf 15235113123)) (lf 119311307530437) (lf 1474571) (lf 7231799291609604079624))) (node (node (node (lf 900799099506311300) (lf 7305577262904345001996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174686383) (lf 999907975236288582) (lf 16174686383) (lf 16174686383)) (lf 62129454243913) (lf 8265060165114212745244)) (node (node (lf 14161191059) (lf 720657309608706068) (lf 14161191059) (lf 14161191059)) (lf 14161600707) (lf 140204243271870) (lf 131956697628784)) (node (node (lf 2214846491) (lf 7305658338692754096160) (lf 2214846491) (lf 2214846491)) (lf 118760746303624) (lf 3473761) (lf 17047519358)) (node (node (lf 10847144912193109417990) (lf 8191327237512327004198) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 136354006204616) (lf 1736839) (lf 7305631303900850290696)))) (node (node (node (node (lf 1597573) (lf 765686710423339016) (lf 1597573) (lf 1597573)) (node (lf 10994466657705893576714) (lf 96764003221552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 140202833862815) (lf 1008900880973791256)) (node (node (lf 7527046286980976582794) (lf 7305631306099873546252) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 34638307581975) (lf 132507192058031) (lf 8265006130714777223212)) (node (node (lf 84022336846697872777953286) (lf 999880488116797460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8412670172896167502018) (lf 3260687) (lf 16644571200)) (node (node (lf 35736342732825) (lf 8191237162221244547104) (lf 35736342732825) (lf 35736342732825)) (lf 13758931085) (lf 3187075) (lf 13556645962))) (node (node (node (lf 2483134469) (lf 855758701360300040) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 108864000032838) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101264032) (lf 1080976068271767576)) (node (node (lf 1433759) (lf 882782498147827724) (lf 1433759) (lf 1433759)) (lf 96114251527134608588390430) (lf 1657386792662138928) (lf 12886376512)) (node (node (lf 10330573015638421454868) (lf 891813891356016662) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1035941177349128326) (lf 3211559) (lf 9371981927318366765128)) (node (node (lf 1008911880453062800) (lf 999887085186564128) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 16040845519) (lf 1138712) (lf 5682263782215928414216))) (node (node (node (lf 319495) (lf 909801898499457032) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 891820485338775620) (lf 16040452267) (lf 16040452267)) (lf 131407143526599) (lf 7527046286976412385308)) (node (node (lf 10805715085) (lf 7231817312605183361044) (lf 10805715085) (lf 10805715085)) (lf 106115624272048) (lf 16712122552) (lf 14631207002)) (node (node (lf 18143888187405) (lf 7010483408616565243930) (lf 18143888187405) (lf 18143888187405)) (lf 57729259970569) (lf 3522881) (lf 136354878619750)) (node (node (lf 15369281699) (lf 891813892429758502) (lf 15369281699) (lf 15369281699)) (lf 118761551708356) (lf 16644472971) (lf 8191029983444245594120))) (node (node (node (lf 352267) (lf 6051207673089068548108) (lf 352267) (lf 352267)) (node (lf 16174817457) (lf 972886378143219782) (lf 16174817457) (lf 16174817457)) (lf 199018987479114) (lf 1026943870812553244)) (node (node (lf 14161240211) (lf 6493992585651732906004) (lf 14161240211) (lf 14161240211)) (lf 8338874188302428700867) (lf 3195139) (lf 136352864206902)) (node (node (lf 4228112411) (lf 747685506053357600) (lf 4228112411) (lf 4228112411)) (lf 58829979639883) (lf 3424615) (lf 139654083887216)) (node (node (lf 11879637157) (lf 792726999885283370) (lf 11879637157) (lf 11879637157)) (lf 190221820584010) (lf 1867915) (lf 720650714149552136)))) (node (node (node (node (lf 1204363) (lf 792708306576998408) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 891817192172601406) (lf 11745452195) (lf 11745452195)) (lf 1008928926708908190) (lf 1474584)) (node (node (lf 81605370723245044590002182) (lf 828752500785184780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 16711688377) (lf 140203773452463) (lf 1117004869317263404)) (node (node (lf 10134634630) (lf 7305631311597431685142) (lf 10134634630) (lf 10134634630)) (lf 8412670172895966150788) (lf 3277079) (lf 1117015865775882304)) (node (node (lf 87046200935750735069642768) (lf 7969885240535582031904) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6376005711) (lf 3383707) (lf 5460866824533992112136))) (node (node (node (lf 9463472261) (lf 7453367386077380771848) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 122058139484240) (lf 4228259887) (lf 4228259887)) (lf 15504007363) (lf 1867800)) (node (node (lf 1187857) (lf 891789699013197836) (lf 1187857) (lf 1187857)) (lf 140200686117039) (lf 2023635) (lf 125357748813896)) (node (node (lf 10404368998033136959498) (lf 101165136936982) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 40136939708425) (lf 3244331) (lf 1144050658216755272)) (node (node (lf 11208532131) (lf 8191147092427720228900) (lf 11208532131) (lf 11208532131)) (lf 62128917192777) (lf 864785695783780396) (lf 7305577260705321746440))) (node (node (node (lf 1368199) (lf 8191327221019652587528) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 999906875724660804) (lf 1450033) (lf 1450033)) (lf 135805726941351) (lf 8855211860285916020764)) (node (node (lf 11879587985) (lf 693635713455046676) (lf 11879587985) (lf 11879587985)) (lf 1597507) (lf 2089087) (lf 1474666)) (node (node (lf 86322065875085) (lf 720660609754202138) (lf 86322065875085) (lf 86322065875085)) (lf 57730333745161) (lf 3227975) (lf 15302606938)) (node (node (lf 12148056197) (lf 882796793409601574) (lf 12148056197) (lf 12148056197)) (lf 1777753) (lf 900825487650652224) (lf 6272586614173472079880))) (node (node (node (lf 1400971) (lf 7231799293808627335180) (lf 1400971) (lf 1400971)) (node (lf 1482931) (lf 111057654382666) (lf 1482931) (lf 1482931)) (lf 1974445) (lf 1035953269090598940)) (node (node (lf 117108525670547) (lf 882806691967041556) (lf 117108525670547) (lf 117108525670547)) (lf 125907571876035) (lf 3514795) (lf 126459138850870)) (node (node (lf 6375858207) (lf 792721502327144480) (lf 6375858207) (lf 6375858207)) (lf 8043708269824413548682) (lf 3342697) (lf 136355549839472)) (node (node (lf 11879637129) (lf 909820590197129258) (lf 11879637129) (lf 11879637129)) (lf 122060489244874) (lf 2031755) (lf 738665112659066888))))) (node (node (node (node (node (lf 548869) (lf 747672310303211528) (lf 548869) (lf 548869)) (node (lf 12416589961) (lf 1071957878195994672) (lf 12416589961) (lf 12416589961)) (lf 69825498701915) (lf 10469212184)) (node (node (lf 81000833945388945089052676) (lf 7231817308207136849932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 1071978764487606352) (lf 101716973740181) (lf 101716973740181)) (lf 1957999) (lf 1144050655263965212)) (node (node (lf 117110136283269) (lf 7453367392674450538516) (lf 117110136283269) (lf 117110136283269)) (lf 112713432342661) (lf 3195149) (lf 139654620758070)) (node (node (lf 10671579287) (lf 101165807829024) (lf 10671579287) (lf 10671579287)) (lf 1679437) (lf 3285391) (lf 139654620758122))) (node (node (node (lf 1597603) (lf 101164197216264) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 909834889216999492) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457315920) (lf 136352327270424)) (node (node (lf 1695889) (lf 792710507210866700) (lf 1695889) (lf 1695889)) (lf 12752142506) (lf 9372026984762097385646) (lf 136354744074284)) (node (node (lf 18143619768329) (lf 720658410730946582) (lf 18143619768329) (lf 18143619768329)) (lf 113812943986883) (lf 3391773) (lf 1117004871196311624)) (node (node (lf 123705863938193) (lf 909815092638990368) (lf 123705863938193) (lf 123705863938193)) (lf 7449731143) (lf 85771235328024) (lf 6124949611188743929864))) (node (node (node (lf 11074117765) (lf 7453376393276635529224) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 882809985938522174) (lf 7449468967) (lf 7449468967)) (lf 1892455) (lf 1080987063388209176)) (node (node (lf 2214731785) (lf 828744804740546580) (lf 2214731785) (lf 2214731785)) (lf 1581121) (lf 135255098540210) (lf 136353133527116)) (node (node (lf 14698143899) (lf 891795194960723990) (lf 14698143899) (lf 14698143899)) (lf 48933166964745) (lf 3260721) (lf 139651667968076)) (node (node (lf 12013854883) (lf 882795693897973796) (lf 12013854883) (lf 12013854883)) (lf 14698569923) (lf 14228553863) (lf 6272568599774962565128))) (node (node (node (lf 9740205138888510980100) (lf 6272559594774731063308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124826914795126800) (lf 8191264204709729747014) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1071983720075411622) (lf 1116998271173656604)) (node (node (lf 10134659219) (lf 7231844334202947633172) (lf 10134659219) (lf 10134659219)) (lf 14161584323) (lf 140204310257855) (lf 136354475704416)) (node (node (lf 86321998758028) (lf 7305649331493499338784) (lf 86321998758028) (lf 86321998758028)) (lf 118760746303684) (lf 3277151) (lf 1867882)) (node (node (lf 56628540137507) (lf 999890383050244134) (lf 56628540137507) (lf 56628540137507)) (lf 136904298930377) (lf 13422878792) (lf 693629116385280008)))) (node (node (node (node (lf 1138821) (lf 6494019600652427411464) (lf 1138821) (lf 1138821)) (node (lf 101166882275464) (lf 891809488611885104) (lf 101166882275464) (lf 101166882275464)) (lf 140202833862875) (lf 864785690750451736)) (node (node (lf 6346382602072256233604) (lf 6272613637970259607564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 101167217918100) (lf 69826438324327) (lf 12081004588)) (node (node (lf 954862087049461892) (lf 891794097059708948) (lf 954862087049461892) (lf 954862087049461892)) (lf 125908377247941) (lf 3162383) (lf 14228652096)) (node (node (lf 14966579351) (lf 855771895499833376) (lf 14966579351) (lf 14966579351)) (lf 44535388872717) (lf 3482023) (lf 10738073632))) (node (node (node (lf 1409359877) (lf 1071957875511640072) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 1071964475802632260) (lf 11611234445) (lf 11611234445)) (lf 15101313240) (lf 1080973869248479256)) (node (node (lf 1302663) (lf 101164465651724) (lf 1302663) (lf 1302663)) (lf 1564735) (lf 62129856913457) (lf 14228553782)) (node (node (lf 48930482233365) (lf 6494019608349008805910) (lf 48930482233365) (lf 48930482233365)) (lf 927851487757353094) (lf 3195173) (lf 1117012567777820744)) (node (node (lf 1008894837821505680) (lf 1071944679627030560) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16040714443) (lf 109960223064088) (lf 7305541231908302716936))) (node (node (node (lf 13221798021) (lf 891787499989942280) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 104460584615998) (lf 16040468655) (lf 16040468655)) (lf 61029808136231) (lf 16643866648)) (node (node (lf 5436088337) (lf 5903651739295679725588) (lf 5436088337) (lf 5436088337)) (lf 175926222913568) (lf 139654621749478) (lf 131955623886960)) (node (node (lf 18143888236565) (lf 82470352060438) (lf 18143888236565) (lf 18143888236565)) (lf 44535120437257) (lf 3408193) (lf 2031828)) (node (node (lf 8338730055520019054755) (lf 8191264186018032074788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119311307530389) (lf 1474699) (lf 7305586267904576503816))) (node (node (node (lf 1138699) (lf 7453151215494289850380) (lf 1138699) (lf 1138699)) (node (lf 132504104607919) (lf 108858631127110) (lf 132504104607919) (lf 132504104607919)) (lf 197919610052710) (lf 8855355975473992138780)) (node (node (lf 10403111059) (lf 8191075026037589147668) (lf 10403111059) (lf 10403111059)) (lf 15235342531) (lf 140204243140798) (lf 16644472938)) (node (node (lf 2214846487) (lf 7453232291282698944544) (lf 2214846487) (lf 2214846487)) (lf 118760746287240) (lf 3490145) (lf 131956831289446)) (node (node (lf 15503515811) (lf 999890383721447462) (lf 15503515811) (lf 15503515811)) (lf 136354476007624) (lf 16644735111) (lf 720650712538939400)))) (node (node (node (node (lf 1138823) (lf 7231916385199915925512) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 999895881279586352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 140202699612367) (lf 94565113888792)) (node (node (lf 7527046286980775231620) (lf 7453205258689818394636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12953526453) (lf 140203907735759) (lf 1116998272247398444)) (node (node (lf 10256632915856606773254) (lf 5903651740395191353366) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7822338331541218279556) (lf 3293455) (lf 1026940574693539904)) (node (node (lf 53328528777241) (lf 882793494874718240) (lf 53328528777241) (lf 53328528777241)) (lf 112713499443340) (lf 3219847) (lf 122059347443786))) (node (node (node (lf 4630618117) (lf 8191210127429340741640) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1071965575314260038) (lf 1433647) (lf 1433647)) (lf 15504023779) (lf 136353132675096)) (node (node (lf 1695903) (lf 882782499758440460) (lf 1695903) (lf 1695903)) (lf 12953575599) (lf 16175194289) (lf 1080969475765698624)) (node (node (lf 1269787) (lf 101165136740374) (lf 1269787) (lf 1269787)) (lf 1646665) (lf 3227943) (lf 136352864485448)) (node (node (lf 2617548835) (lf 828755800930730020) (lf 2617548835) (lf 2617548835)) (lf 53331750395977) (lf 126452897726488) (lf 5903624711100845686792))) (node (node (node (lf 581639) (lf 972852292208951304) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 909834882237677636) (lf 12819226791) (lf 12819226791)) (lf 131407143526567) (lf 8264916049926136627228)) (node (node (lf 11879456909) (lf 7305604288900155785236) (lf 11879456909) (lf 11879456909)) (lf 106115624272032) (lf 136905708208312) (lf 15033860192)) (node (node (lf 1279039888305635348) (lf 7231844337501482516506) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 57730333810761) (lf 3547567) (lf 16644735082)) (node (node (lf 125906229436579) (lf 999900283486847014) (lf 125906229436579) (lf 125906229436579)) (lf 118761551708308) (lf 105562176487478) (lf 675614717875765256))) (node (node (node (lf 614411) (lf 6272568601973985820684) (lf 614411) (lf 614411)) (node (lf 16174686353) (lf 999907975907491910) (lf 16174686353) (lf 16174686353)) (lf 199018987479082) (lf 8486511165991677591580)) (node (node (lf 7748434236364146507923) (lf 8191102047635353419796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1613893) (lf 3293443) (lf 116561923375158)) (node (node (lf 6375596059) (lf 7305676353091263610912) (lf 6375596059) (lf 6375596059)) (lf 113813212455107) (lf 3178857) (lf 136354744500320)) (node (node (lf 12416508069) (lf 101166478917674) (lf 12416508069) (lf 12416508069)) (lf 190221820583962) (lf 15436144742) (lf 6272631650169745866760)))) (node (node (node (node (lf 1335435) (lf 792708308187611144) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 104465953325118) (lf 783720904639398026) (lf 783720904639398026)) (lf 1144037465621479582) (lf 16643440664)) (node (node (lf 1187979) (lf 738667311682322444) (lf 1187979) (lf 1187979)) (lf 136352328261812) (lf 1144046262788341966) (lf 136353670332460)) (node (node (lf 10604437638) (lf 7453205264187376533526) (lf 10604437638) (lf 10604437638)) (lf 8412670172896167501956) (lf 3424537) (lf 1035953271506518080)) (node (node (lf 87046201075363972919820304) (lf 8191246169420499304480) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5302214727) (lf 3408255) (lf 5534653800828964536328))) (node (node (node (lf 10000343173) (lf 882780299124572168) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 12348883024) (lf 7449485359) (lf 7449485359)) (lf 15504007331) (lf 2031640)) (node (node (lf 1140957193) (lf 76972793921548) (lf 1140957193) (lf 1140957193)) (lf 140200686117023) (lf 2023603) (lf 1080973873812209736)) (node (node (lf 10671595675) (lf 1071957876451164182) (lf 10671595675) (lf 10671595675)) (lf 48933703852103) (lf 3260715) (lf 136353670594636)) (node (node (lf 11476967587) (lf 792723701350400036) (lf 11476967587) (lf 11476967587)) (lf 101553310987325458780586000) (lf 11543863340) (lf 666607517010395144))) (node (node (node (lf 1630343) (lf 972852293282758664) (lf 1630343) (lf 1630343)) (node (lf 35737416622125) (lf 107759119499332) (lf 35737416622125) (lf 35737416622125)) (lf 131407143297191) (lf 136349911269404)) (node (node (lf 792721505079361672) (lf 6125039689778361270292) (lf 792721505079361672) (lf 792721505079361672)) (lf 4765294659) (lf 69826438225983) (lf 16107602032)) (node (node (lf 88521223348365) (lf 101165405175834) (lf 88521223348365) (lf 88521223348365)) (lf 119310502125765) (lf 3391821) (lf 15302656096)) (node (node (lf 15369412773) (lf 7453376409769309945894) (lf 15369412773) (lf 15369412773)) (lf 53332287234073) (lf 12886007872) (lf 6493947543058389352456))) (node (node (node (lf 1663115) (lf 7453160222693544607756) (lf 1663115) (lf 1663115)) (node (lf 12148170915) (lf 999910174930747466) (lf 12148170915) (lf 12148170915)) (lf 1876173) (lf 1080989265364385820)) (node (node (lf 117110136283283) (lf 891813891221798932) (lf 117110136283283) (lf 117110136283283)) (lf 117111747289283) (lf 3178761) (lf 15301689398)) (node (node (lf 10805829787) (lf 8781442900588476366880) (lf 10805829787) (lf 10805829787)) (lf 927853687049044106) (lf 3391851) (lf 136354877751398)) (node (node (lf 12416508041) (lf 93465468338218) (lf 12416508041) (lf 12416508041)) (lf 122060489244826) (lf 126453166194790) (lf 6272640657369000624136))))) (node (node (node (node (node (lf 286739) (lf 8191102041038283653128) (lf 286739) (lf 286739)) (node (lf 101166882275492) (lf 7305793455477668479024) (lf 101166882275492) (lf 101166882275492)) (lf 12913153249393756454942) (lf 125354794778648)) (node (node (lf 81000834017446539126980612) (lf 7305604284502109274124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 130849266532432) (lf 99517816152213) (lf 99517816152213)) (lf 62129856929895) (lf 900818893063913516)) (node (node (lf 810733704834072708) (lf 882786896194338836) (lf 810733704834072708) (lf 810733704834072708)) (lf 125908377215173) (lf 3244301) (lf 1117002671636152384)) (node (node (lf 12819095707) (lf 972878685319921696) (lf 12819095707) (lf 12819095707)) (lf 44535388921925) (lf 3375473) (lf 1144050660901109872))) (node (node (node (lf 7158066364012550996100) (lf 972878683709308936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 107764488208452) (lf 26941055082509) (lf 26941055082509)) (lf 1585320401457315872) (lf 918844280247222296)) (node (node (lf 1302667) (lf 882806691430170636) (lf 1302667) (lf 1302667)) (lf 12752142490) (lf 1144045712428351662) (lf 1117019162968637484)) (node (node (lf 48930482233367) (lf 6272631657866327261206) (lf 48930482233367) (lf 48930482233367)) (lf 127007083520195) (lf 3244321) (lf 15302459464)) (node (node (lf 123708011454621) (lf 972865486348484640) (lf 123708011454621) (lf 123708011454621)) (lf 7449862223) (lf 12080701464) (lf 6272523563778688778248))) (node (node (node (lf 13221601413) (lf 891787498379329544) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 882809987549134910) (lf 11879702699) (lf 11879702699)) (lf 61029942616135) (lf 136354475016216)) (node (node (lf 3288473609) (lf 675621313334919188) (lf 3288473609) (lf 3288473609)) (lf 35738356162593) (lf 17114800375) (lf 1736884)) (node (node (lf 14698111123) (lf 8191246163922941165590) (lf 14698111123) (lf 14698111123)) (lf 57729259986953) (lf 3244351) (lf 9372026965513663807564)) (node (node (lf 15235080355) (lf 891802891542118436) (lf 15235080355) (lf 15235080355)) (lf 14698569875) (lf 14228553867) (lf 6493929528659879837704))) (node (node (node (lf 13490004101) (lf 7010429357724455305228) (lf 13490004101) (lf 13490004101)) (node (lf 11879702701) (lf 8781560015069509140550) (lf 11879702701) (lf 11879702701)) (lf 1108012517094375590) (lf 8265042150715703230492)) (node (node (lf 10403094675) (lf 7305631310497920057364) (lf 10403094675) (lf 10403094675)) (lf 15235326147) (lf 140203773386943) (lf 126459139489894)) (node (node (lf 87971467526284) (lf 738678305187987488) (lf 87971467526284) (lf 87971467526284)) (lf 110514207752328) (lf 3318163) (lf 16107995248)) (node (node (lf 10846928735012479320070) (lf 91266445082662) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 123159866671304) (lf 981894679258415176) (lf 828750301493461000)))) (node (node (node (node (lf 1204357) (lf 7305676339897124077576) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 8191246178216592326704) (lf 101166882259080) (lf 101166882259080)) (lf 123710025195679) (lf 918828887084204056)) (node (node (lf 7526974222789667537028) (lf 7010483400919983849484) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 99517749035156) (lf 140203907735783) (lf 1080962878159061036)) (node (node (lf 954862087519248516) (lf 909808493958610964) (lf 954862087519248516) (lf 954862087519248516)) (lf 117111747289221) (lf 3211535) (lf 136353670496320)) (node (node (lf 14966841503) (lf 7305793446681575456800) (lf 14966841503) (lf 14966841503)) (lf 1495239061920104516) (lf 3252619) (lf 10738270240))) (node (node (node (lf 4630585349) (lf 7231979435594699227144) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 108863999836230) (lf 97318390243469) (lf 97318390243469)) (lf 15101313184) (lf 136352864206872)) (node (node (lf 1433735) (lf 101164465848332) (lf 1433735) (lf 1433735)) (lf 69823350956087) (lf 62129454063665) (lf 1474614)) (node (node (lf 48929945329673) (lf 855785094336987158) (lf 48929945329673) (lf 48929945329673)) (lf 1035937878814244998) (lf 3227941) (lf 136354744303688)) (node (node (lf 1008911880453079196) (lf 8191327234213792120864) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14966972615) (lf 109960491499544) (lf 7453115184498247565320))) (node (node (node (lf 73735) (lf 8781541966586139164680) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 999903577860980798) (lf 11745452199) (lf 11745452199)) (lf 1612349146718330950) (lf 139654620758040)) (node (node (lf 5436219409) (lf 6272586620770541846548) (lf 5436219409) (lf 5436219409)) (lf 106115691389089) (lf 136905775325369) (lf 16644735156)) (node (node (lf 18143888236557) (lf 999881587628425238) (lf 18143888236557) (lf 18143888236557)) (lf 57730333745221) (lf 3473729) (lf 136354073313370)) (node (node (lf 1315075282931302404) (lf 90166933454884) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 117112149942421) (lf 123157383012448) (lf 675614716265152520))) (node (node (node (lf 106507) (lf 666609716033650700) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1071965570347958342) (lf 12953460909) (lf 12953460909)) (lf 197919140266056) (lf 123155772080156)) (node (node (lf 12013723795) (lf 720657311219318804) (lf 12013723795) (lf 12013723795)) (lf 14161633475) (lf 140203706269886) (lf 136355549446256)) (node (node (lf 4228128799) (lf 747685504442744864) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 3514795) (lf 16644882534)) (node (node (lf 15503581351) (lf 8781650069469870669862) (lf 15503581351) (lf 15503581351)) (lf 1794139) (lf 15033491552) (lf 7969714090555602108424)))) (node (node (node (node (lf 1204359) (lf 7305703361494888349704) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 8781650074967428808752) (lf 11745468587) (lf 11745468587)) (lf 140202699612319) (lf 136350984929304)) (node (node (lf 647185) (lf 720652911562194956) (lf 647185) (lf 647185)) (lf 136902151184565) (lf 140203907735727) (lf 1117002670293975084)) (node (node (lf 86871553228934) (lf 7010456384819777716246) (lf 86871553228934) (lf 86871553228934)) (lf 8412634141899923931268) (lf 3162391) (lf 1026943873228472384)) (node (node (lf 53330676293661) (lf 7453376406470775062560) (lf 53330676293661) (lf 53330676293661)) (lf 5436465227) (lf 3416479) (lf 14898937936))) (node (node (node (lf 4630683653) (lf 855758702970912776) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 111063023091786) (lf 3288719403) (lf 3288719403)) (lf 15369789635) (lf 16644735000)) (node (node (lf 1695919) (lf 891789697402585100) (lf 1695919) (lf 1695919)) (lf 12953575583) (lf 16175186096) (lf 918844287226576968)) (node (node (lf 10404098780955983101962) (lf 972878684648833046) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 44535120453701) (lf 3260711) (lf 1144024264971468872)) (node (node (lf 2885984291) (lf 765702103586127908) (lf 2885984291) (lf 2885984291)) (lf 62127843418185) (lf 139647305891864) (lf 828743704423596040))) (node (node (node (lf 1122439) (lf 999873890375827464) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 909834883848290372) (lf 16040452263) (lf 16040452263)) (lf 127008828350631) (lf 8486276978811053899804)) (node (node (lf 10805715081) (lf 7453178241490100633620) (lf 10805715081) (lf 10805715081)) (lf 869299194036617376) (lf 136905708208312) (lf 1867956)) (node (node (lf 88521223397525) (lf 7305631313796454940698) (lf 88521223397525) (lf 88521223397525)) (lf 48933703852041) (lf 3162439) (lf 136355549708400)) (node (node (lf 12148121765) (lf 1071957877524906022) (lf 12148121765) (lf 12148121765)) (lf 117112082825364) (lf 1105974) (lf 5903651732698609958920))) (node (node (node (lf 1155211) (lf 6493929530858903093260) (lf 1155211) (lf 1155211)) (node (lf 132504104607889) (lf 8781650087062056714310) (lf 132504104607889) (lf 132504104607889)) (lf 1974501) (lf 8855446047466539712540)) (node (node (lf 1220629) (lf 6494019607249497178132) (lf 1220629) (lf 1220629)) (lf 112713432342723) (lf 3318163) (lf 16644735030)) (node (node (lf 4228112407) (lf 7305703374689027883040) (lf 4228112407) (lf 4228112407)) (lf 120410416455883) (lf 3211625) (lf 1144050659827368032)) (node (node (lf 11208532105) (lf 8781505956480817807402) (lf 11208532105) (lf 11208532105)) (lf 190221619118106) (lf 2031751) (lf 6493992579054663139336)))) (node (node (node (node (lf 1597579) (lf 855785093397463048) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 999903583229689918) (lf 1417261) (lf 1417261)) (lf 1144037465621381278) (lf 12885426200)) (node (node (lf 1187975) (lf 828755799320117260) (lf 1187975) (lf 1187975)) (lf 12819259547) (lf 1144046262788341934) (lf 11543593004)) (node (node (lf 18143619768341) (lf 720658409120333846) (lf 18143619768341) (lf 18143619768341)) (lf 12027628456416746422278) (lf 3195163) (lf 125357211336768)) (node (node (lf 106113677910173) (lf 891800694129475616) (lf 106113677910173) (lf 106113677910173)) (lf 6375989323) (lf 3473791) (lf 5682227753418909384712))) (node (node (node (lf 11074084997) (lf 7969876220142187741192) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 130854232637520) (lf 3154468903) (lf 3154468903)) (lf 1035953273856082082) (lf 17046683672)) (node (node (lf 2214731789) (lf 999876090070286348) (lf 2214731789) (lf 2214731789)) (lf 17114325167) (lf 1859795) (lf 116561924227148)) (node (node (lf 10537361555) (lf 7453367393773962166294) (lf 10537361555) (lf 10537361555)) (lf 57729796874311) (lf 3309867) (lf 1144030867275890764)) (node (node (lf 12013838499) (lf 101166076264484) (lf 12013838499) (lf 12013838499)) (lf 14698586323) (lf 1035922481624170540) (lf 8191020976244990836744))) (node (node (node (lf 1122313) (lf 999873891047030792) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 972885278631592004) (lf 62125695688749) (lf 62125695688749)) (lf 135805189808295) (lf 105563585773596)) (node (node (lf 1204243) (lf 6272613642368306118676) (lf 1204243) (lf 1204243)) (lf 5033746499) (lf 210015244632158) (lf 2031796)) (node (node (lf 720662262378037388) (lf 882790194729222170) (lf 720662262378037388) (lf 720662262378037388)) (lf 110514274869385) (lf 3244369) (lf 131956428636256)) (node (node (lf 15369281669) (lf 891803991053746214) (lf 15369281669) (lf 15369281669)) (lf 123709622493385) (lf 12886040640) (lf 7231817306008113594376))) (node (node (node (lf 1155085) (lf 675616915288408076) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 999917870841004112) (lf 12148170899) (lf 12148170899)) (lf 1876141) (lf 136354743943196)) (node (node (lf 99516339626117) (lf 101165002522644) (lf 99516339626117) (lf 99516339626117)) (lf 125908377182403) (lf 3227913) (lf 16644866102)) (node (node (lf 10805829783) (lf 855785095008075808) (lf 10805829783) (lf 10805829783)) (lf 981897982156300426) (lf 3441003) (lf 1117024664419172454)) (node (node (lf 12416589989) (lf 999892582744703018) (lf 12416589989) (lf 12416589989)) (lf 122060489179290) (lf 136354878021734) (lf 6494001586253917896712))))))
set_option maxRecDepth 524288 in
private def p16200 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x592440c07d00f210341ff486580f62204432814f02a2237a432c88100ee01ec432814d1119223e03e8079111d233e03b807902c5223e1df8400910301dc03d8079110225440a988ce89fb0e7427e488380ee01e4433c88310ce238c0a8888e9107220c4a9488982a60534444488391a2054c4414867829a053c43341cb808e02420e4c1c90396131228ac4c503960aaa039c073046e1452004c053036a0022590c0db163f060405c4b1d81b62c6e0c180b896330ec4198403f807e01aa588cb11017201e4155486987120e1c4344b178442084a285c2230a152c56024810c8a17020c2858212962705c4071807084cb00cc1324b1180f6094405c4535809a009a159c535056509961c48227010e06162a1826481db06140768118961f15842b2848908e52c3613782d896170a6c26c410f83ae0a2a085c10f001e042a584c25105852c1e1df83d2863b0ecc25243138626004c18e4b0584f60aaa581c3bf07ad2c060ee829095ff069c16a4afd82860ff257dc27305b12be60cc842895ef04041eb4af5887210dc0134af3877e0fea24bc497092a2bc6576842e95df125c05c4aed834a068405c4aeb82060a3a574c1dd05152b9e18383d2837b06f410e4ae584de0b4a571c4e5054d2b8603b80d301712b7e170835d0659145e023808e89fb0b7c1a3832109fa0192018c03100a202fc56f84090a2e140a56fc153010529e60c081b094c70fbc20d445988b20e6c1d18a6288b329e41cc8a6488a7114c22c84c495bb092c13c4aad85da0bac262411385260384556851b02252b6e173831495832b040424ad9816606aa56bc18103552b5615b80b895a70464011832c95670ebc1994ab1875e0cc228cc51903352a661708597875e0cb210ac02b017a08522cac47d0631164e170832c8b23009418b453184721124256853103d1163e12c84a48b1b00840f1458585c20cca0dfc1bf03c516061cc8996842b020c28582148af7154c16542e785ce0b94262457980de2aca27bc05309ed0ef606483bc881305b4204413786ae2a62032c04f00c90186027806080c7013c031407180e204da0f3c05303cd021e0378086842b01cc10a413980e204e209dc07102750c8602a8320810701bc041431f80aa0c7a191c055064507ae02981ea82270144089408580de02121c7c3b9071d15ce2c885728a3b164428e455d8b2e1572292c5970a4915be2c785788aab164c55840098b2600222a9c5550aa515b62b7856c8ac715bc2b145658b1a16022a5c54b0af514b62c285648a53161429444f18b2a14b2004c4f100112ab60298aac95a31324552424f80f6093a1bdc07d06f5025603b8094812301dc048437d80fa0df21c0c07d070107c602d81f0843b01ec10e406b80ae01aa047c077011d023603b808c812701dc049411980b20462547c079151d052603c8148865f0174197433180ba0cc2567c4c909a12a561748a94836701040d94a8b80b62a2a29bc0590a6d23a6072811b80b2046a297c52f0a75225644a814f029a21b244ac89502a223a2131c23b01960b1c131411d80b205fc08e433380ba0cca566c18308412b2e21585678306107a2a4ca9b083d151e2b385488a6b14d42c78546957701bc06082270066020a29cc3e509a114be2c7852f039d13d600484f50a711026070811f022507a602981e88137102404d8abb0ac9144e289809a89fb155c27e4aad847e2ab2564c07b048e02e21bfc07d06fd0e0e03e8382877b0d341de450d813614342c984fd00c9157e27f855e9563143404d44f789ee07a2279c00901362ac4279453f8ace14fa563c059031a046208bc0e5022d143e287809a958313fc283421380e6084a285c53f0ace142a117c07701aa08bc56044f58ace13d255dc5850a25145628a809a8b170b64069858a8317034455d411780b2062c08b4ac58b1e14d228cc52709ff163c27f411580a2026c28c8114958700f454b45058b2a14122a0c54104c92b06022808c957f069c16c4abd8182089c1324abb80ee00ec04645118a22026a2adc58f0ab52ae60c58ab780b2047255ac0b900360462559c08304c6150e28285950a85146628c858f0a21162e03b815d0b15145e2c985169557018404d8aab09f914862c285208a3f165428f45578b26155a558c5950a1d14de07281168a37146c2c28536955f16742bec5970af913de29c809b09ee1452556c1b903cd150604d85411557164c286458b8086023227cc4f90b152aa60ee89a68603123c27541c786020f4a0e2c1c5038e1312553c29b09a52a961f184d0884f06542134551816e107a27dc56d09f615441654aa3898e13aa079c0f301e2131213bc2a705520a0410e426d84ee09b405c443f8042008c21f424f849e0872550c3e109a12a7e007802306292a7615382ab00f606f4128821c883b0ba420e49a7852a0a2a1a1c34313360cfc4d3434386aa0d0c4cc4849953a215419f8848953b2a6442c8343108d14c613285310b26150254dc0a5016a06b254cc355067a2132196c05d06592a5e02b80d700d5070613d828a837f06fc0e084c4952b01741d4832c9527017426884c90665135e26484d68367035c02b836300d506be0d980a1035d2a461f284d8883b01f41d4837a8833107405a84188b3707840ea802687ef0dc41fb45998b361662547c0f302912a361e083c3004d2a2e0e1824f03e1) (q (ReplayFast.packedGroup 6 0x2c25a1c197164929c6026804907ad1596246856514e12d0616182a4955f29c4557848d09bd2cfe1618276967b087415248c5897a1304230485b90b623b41d688c496770ae44034b39897613b2590c27305a514462b7851084eb09d405c4b0184a60a9257bc4c709d10116022809494e70bbc59c4a71891a11ca534c3ad0171294617483a906f915ee2bd85a2900f201c27645258a4a1532320c19703261902520c06b041118863108660946302d416146f1861e2bda377c0e7020d1b9637786f10dc927be0118013021927ae0d8816292e30ae44b849e5875a128a378c6e3161e1bc24f0c4350baf132423041378bae04da4d7c0b3036115962b2859f09c1267624584e0930305f405c4621832a18820aac19702a925c627784ed09961de24abc4c709d9251e12984a2800708ec0014579818215e2089c1770225021e019808688d30d1c234493184962c82495c2af09c5242e14a8b0088130144204490184f60a92464c8491192024247ac21d04a6091c25b48ed86fe0df41778afc91c3081425b48c98022004c10e80b706f9231627484ef09760a841fe488782860ffa42dc14307fa130c15548498146029410e802506f9211e1238208906b0ebc56f4827804a07c2403c4bd05491fc61ef842c8faf069c21747d3828617d23e4c4d309a2118c23083af15be07d422147bf89922a9a3dac3e307a612ec26847a18982119a3cdc27b054d1de61d6825309411cde23587788e670d042ed47318e621ccc24387368e63122c24487308baf0d144244229855608a454e4137868a216409b885c868b0d142eb41e7836a090c0f345f5877e0ff229fc4c505ce127e21e8026849f070c12741bb837607c224ec49d016e127a039c2130a7e01ca2f7c2610599176e2ed834d06a629b228cc16d018a14622f5c34b108d11a619f84688a33049428c8060810f089c04345db8bb629422f4c48b0bcb0abc2704345868a0d1c1a08a808bbb21441c587b08bb70d6452945d78bae0d5c1ac8a728baf29a41ad8a6c8bab1eec4858359121911a619c883c86770cec52e446588d212e423240ad815a16d604f81b08b6324c4092898089ab13544ab8151112513560a9814d110d02c60da850a80b301643da879b029e1eca02cc0590f4205443eb405982a605343cf400b801613542f283e30bd5002e05680b1013e16c40d8800b00b22cec2da405980ba01641ac8341129204944cf45b580ba015c3f9833f0fd502c614d85d509a6132405885b50bb6016c3df89d48bab13542ea83e30536134c26480b10bb617d447a45d58bca0a6c005805709a602c42ed8341067e217a26ac5d5001613542eb805d00ae216c1a08a708baf02c426844d589aa17922eac5d509ab017402b836a80171354058800b09a117562d885ef07ba1792058c0b1015a175226ac00b09aa015c2f785e90f92216c2eb85dd0b6202b404f8057033206c43f845d780b2015c3e985b10bae049c41a82cf0fe11f2626a829b0bde17743e485b1015a027c02c81990362248a3e4c00b0bba17bc056809f036216c40cc8129135d17a602c805b00ae27ac403892b025216c226ac00b0bd2017402d8a3113aa135426485f58bea1efe2258a408bd302c405684d50bab131c20f45a7904e049c3e4400b816202b42d3841f001516b608f87c8815f02bc092812b118902be47081211231005e3e7811f0f79002e056809f1476005c2d8800b1476015c42b85ad053602ba2d6c05d024a26cc4ce83470bc902be02e8059129e251c49183470b59002e2d885a7016202b404f83e3083e17a40058901002f0a6c0d8400b815a02c420f8017001617540868297015d175602c80570baa1f4c08f87be8bab0164476812b119102be05680b1083e23d40578059002e002c16185d5106a23b40958971119120d602c80570fa60a4c41a490180b2015c3f888ed124517a605685a70162107c4a985e90be920a6414893902422402476c0ad013e005c0058121024a0a6c0d888ed12e30a6408648f5815a027c02d805900ae005c00588071256048409289d511ea25c40868297036125164a289ed13c2111c4f74945928a29d42248a76928b112c2268a888bd3017402d8a8314d6112c4f245db80ba28c22ecc2c90b8b154c2d145a796460a642d385c50bb206642f745d9898e2a9c2ee45d58bb206642ea45c58b8a02b404f84c7154e06c402b87ec8b8b2c8c14c89450b8916b62f485ad0332176a463c1250256231a4a2c4c7154e0f8c4a24b3b8bde06642ee4945815a027c0d88b3b128a179259dc059129a2cec4d54945815a027c0d8805d00b20d1c4a28999167704942d84523886a119a285c23909ed00ee01d80d100d5142605a80a5036101c605280a309ce129a003c2e306f5000e111800300e20004003850a8007148c290853f0a12084c00180828a1708dc2854b3985e2131218dc04b062e0c6c59bc3d106d52cd61d682f106f915862b28560956b016455a4b33898e1342598c48f165f132c27441c787c6071a587cb0f16512cb60b1816100860242595c27f01fa0a3a594c40507e52c9e243847285f70bec1858026964b0abc1654941808e025244fc1d705210c06265830090ff089c44f487b928221fc1c3887a92830e241c589409647131c26949538992134a279c2df09e516662cc84e092a30f7c1e941d983b208ca471c07700f2) (ReplayFast.packedGroup 6 0x1ac619f835910451a7607c80268d1f09f413f80268d0f028c05284a68bb317645b74637951a009c07d83d48bdb1ce41da874681d303a407584c48bb3060c0b043c7878e0ff22ebc18f058516d636183b50d79166615a8ad48b0f0f141be4563875e0daa2b0c421085915760de8900834306840ab8b088a9f028c05082c28a730b84197452d841a00fc103448f834e0c0614a8afa84eb2cc42478301082212dc15f82748a2b0dfc1454513801a043447144e5855e137e2bd85e4893f132429c441d858204f415343f7857e2dac152405d8ac20fda005c00b00b9101e25f83c116b10fd621d849e8793050c153438185fa0f5a1bfc1d103b6009a02ec05d0ed101ce11b8072860b16642c3405d80ba002c3ae42ef8a2614b420342cf84c21762128c3e31665017600586d700ba002c13d8297051a040c3a5405d859e002c02e854f0eb609443b587430dd22c3c5a586ea84a3002c2a782cf00ba1064128875b04f61dac5a687430eca0dc45578b290f2a158c1c082ef05e21684262892b09921bea128c71f0e421c2438a8371169a1e54557837f083a0e041d682f10bae1c7202ec47900161d9c00582cf0a9e017409a876b169a1c443ad83f50ac6168449584df09121bf202ec251097a13442a782cf04a209ec182828316f60a042618479001601741f386f103c60f2436d84190166028405a8279094614542ae868709ca1a3a2aec6c50dba12241308a168a2b1ad435884e587761b921e4cb3f014601ac1e482a9049e211a1e4c25504960822182c25104f6153c370405d96f60f8c182805d0166060413b42518a9e2d14155847907922c2410d80a104f2093c0088a9d04a216d40e38a4087931b8c1678b45004a00845ad83c888c314545a242cf8a9e0b3c23084c309c911860a18afd0802157423044e582860aac272855d16110b3e2a782cf0bda0efc59345ed8286100457e83770aba107a167c27b02860b3a182c05d16de06c4086815d014a004c1828383072916d62da8b448ba3158423945cf804a0f222a7c54d00161b5a2a6c29916450b3e54e82518532070202ec16102c6010c086400b80161b1c02e825108fa0b3a128c47d00ba2e0c005825089cb0ffc47688c9109202d44f5425187d2050c3cd82c1001609ec1558251049e2d1401280190b9e29442a6841509ca139c588846300d20ccc1b542cf84f6050c54e879b05560704167879b04f62db22a6c14310b60ffa167c143056e0b3c59680a51092107c443438f89f2153a02ec47d08ee002c02e86c685eb10d43e4405d80ba09ec0058ae90ea1017602e800b17061d3a02ec05d00162e0c3aa405d84f62aa402e42cd852e2c8a02ec27b00160174574869c80bb002c02e8b830c6d01763ab827b16ee01740058ae90e1e1cf42f6826103320dc42e881dd08860bd4166854d071d1d5e13d800b15d21d5a5c1c27b15d30a645744b7983ba110a5bbc0ff03c20a3a593c143164d2dce25e84d296db2c24050818116592c261558b09054d12ce13084b28b6b004401085b496bf0c2c2214b2789860f1c5a280110b692a16052841e94ff0eac1be4a518b9e2a745a28011004a0c5422149e182c2059406980908f27004401283148d6f010410445d1887210dc5bc45cf898210e45a245b5821a1b8a2aec0a70ab9005603c801516fd15a65ba82a4884b00640e6821b01710dbe196846480bb01e400e8b448017017418682ff06222a14005827b02060a34471828f052e075454e8b7716f204f42da400b950a11dc02e82ff061a0dbc1c083110016131c5ae8b5f0f261092005c05d061a0c1c542847706de0c4417f84190daa1b74362809f00161e5c53f83cb07a2238c5bc8b5f099e28ea212c5d10b9e2de21b7c3bf0fa6050c20083ab16c5027e1dc83bb0d6d0176542847d013e0174542847d08ee131c5c183bf111e1f4c0a1841707a6100c2008b6d07b60dbc5288b7309ce278436a86dd0d820ee421285690afa1b6c59386d897070174542847d08ee2e0436a87938dba1b041dc86d30db60dc43c94b8186fe2d961d583ad15ed2a1636f87b584f6040c0ee828e8ddb121c23a405d96ca0172230c3ab083d02b6233846103de128a02ec05d08fa1bb404fc27b02060a341eb88e3051e0a5c1e083c303c2166c04f80ad17011e5e35c83dd0c351bb602e87b508ee1b5436284190dba1ae41dd87968d8b1b1437046e589122a14362c4050da5017623b847d00ba040c362405d87b20fb41eb83c3078212fc471847d08ee110c362859b00ae01741b346e396de0a9c0c081608d8b1bb437186c506e21b925c0c09102cd2dfe15382a900f62dd25bec07900f60aa25bdc09d014e06c44674b7996ea009c09f8b4496ef238c0b38161039604fc04f802696eb0a04141802696e709dc15480a3119227aa5b8c2b905a92dbe0b0816501a606c2164c2610591091e123821c96db0ae413b82a916d7094c2754b69876613aa5b3c2b909d92d961df888f0fa6050c20083ab0aba107a5b1c30d16c30b8c1be4b5f850210e42624b0f86e22c3a5aec4bb079613425adc4bb079a13425acc46708c62d5e1d8832c8abb02cc0c782768a9b15742a64b55886a110a59dc027050214fa4b8c97116752d4e0ab814896a30fb41e94b4f87c210b25a6c4050eb52d2e23b86d6969310f42624b4781aa02325a2c2ab054e094410e40b18196))) (q (q (ReplayFast.packedGroup 6 0x2a61ac8353120d01ee03d85cc814f089411188f280f70a644a9401593ba0052039c97f024a24ba036c12111f1005603985fb00f602bc12e8015014e006c08c80a9013a01dc0068079020e06ac03682c3166604bc2d2813b068e278c2d7412f80be129c109406d801a006c08380a7023201e403685c7025e090413084a7824204ac48a42618b6e0abc2d4424180f2245c44181210b4901b603e807700da01e4130886111ae234446a88cd017a00ac120816f068e0e74286425d80f6177a109c7b3119902be0578015802a233a097cb330426255a00ac07b014e027400f800d036204bc12e801486e70d1c2ed425d966610ac4ab412f8152029c00d82c3098e2a8428940af80f6029c04e81ab015d01ee03d8079154e12f415540af801a006c08380ab0152029c04e80af0b8e2ad4447807700f204bc1f1821306e6169412e85ae86e701f4090812b0eae247448d83f106e504be02f84a7025e1b0a253cb330152029c03b80790b4a16dc58585a9058616ac1578866815f003400d810700fa01dc03c85b9027622542d980af0bbe02a403b801d0326218c05e802b09fa111422581f111b902be053801b053604640574373868e179a130c07b10ca237c46181250b4909761a3813a842702ac053888f07c2106a0ecc39d09e501ce2f9807303b211fc1098435015601ec03c8b7d05720aac25e82730159084e054809d042507662f9809d01520974039821300e6076403d807916fa0ae4253425d88fe17ca0ecc20513ba0762109c47704f1076603d807905562dcc2e940738be601ec03c8b7d13ba01cc0ec82ab097a2a9c2e941d993ba02a4053809d001a01ec03c82c30ba62ccc591820300d60d8c15584c1088504ee26a886a80e717cc0ec85bb0b7a02a400e81f1014e01f4036801b00f601e408c87b1027616fc1098073102e206440687dd0ffe1f1c1ce823f037205c427b40738ad201f4036807b00f20974111826100e61f6c40887c508da05c41ce8510842701f403b806d00f601e43d387af0f5a1e7c3d487a50f3a06e41ce81710a1504ee03b821302761eb422587a48427205c22587fe827715a405580a900fa01b403d807900e6111c22587fd10061f643e1880b044608dc1ce8171094212a42a040738ad201f403d8079108a203c3f088010f9a08fc0dc822302e2038c2e0821300e614f41b98521027516f65be89dd0b7a0ae42e145bd8b762df405480a700f601e416184a78556129c25e8aa70bfd16ee5be85f3015601ec03c84350b7a1fdc0ec87f50b760aac25e8477015916ee15c85e10b762c8c0fa87a28fef01ec03c87a105551fd621a80ab00f601e40fe8477055612f45b980ad057217822dec5f3086a2df405480a7058a0b0c26589dd08ce16f40fe8b230ba516f62f98b7d0152029c16282c3086a132c23381d913ba174c59181f50b7a1e8e03b807b0bfb1fd42fe87a304421ea22fec223044a1fda253c0a90156129c00e81f1109e112c2fe41d980ee01ec0ec47a1897a1e824f1c3e30b8d17f605480ab094e02a400e81f100fa200c03d89e31016111c2fe49e38ffa11c440549dd80f601e458247b180ee27743d480cf0f61277606080c310351fd63d387f5044e2032427c84f08922002205c4cb16910dde1bb840b07f5274e32383b90c6926d606b803e819306d411c81e8805f03240174955852a2c8249bc3610659248e15c82d28b2300442c8406380c62bda39cc3b30e710f1e0c483c687270e4c0bac47f039505ae0b8816b02ea248a2b4c04f00a201543e64019804a007400c80110ad1248602583d291cf039c07583fc83d7090c0f548e586f20bca46dc5c51649224644889dd088e278a448c44b0892299a442c88502a205344484885910a054c4aa486b91b621aa469c8d3029e239246dc8e7029e2352438c8ef10e2053c46d454582a605444ad452984b2128a0cec19d0a5215122d3c5a70262049449b48ed8042041a465c01f062d0fe60718138800f0eac1fc8006919324441a0890c91830eac003487f824a232a42dc3ef029119d614b84d8801f003c33a418d831a2ada3d9c8c1024a1eca33ac023062d198e4e982931435182633a86090332198a424c0d702fe06c2423cb6f02fe05823f7c03d0219197e06b81b08c3f2adc08d80a1001e01aa1d4c3a905d20cca302c61f0332065c302461f8c3e065432f47d1881a0ff23e4c59912022b2416941e3809a078a3dbc1810f2b035c0d64767951a0f4a3b2c7bf05362a2c103475b889a11245194217842e002a286c04f0a191d5e090812b12451af625e84bb02862b8c57e44f58242047c3f941e7836a13d40f342f588061af2043c0c1010d018e26482f4805f0d3401780628eab012c54f81088ea3131c274825912ad1d3e01e806a8e8f012c18a4743882610ba1fbc51f162503c6275825307ee0aa407881488e7b12545774739849a2c72390c2bd057602e238fc40d085d1c7605180a509451c5605980b50945005605380a905860052388c1a715f5000e060800288b7116c262470f814626ba384c04b02191bf6013813f16fd16b605787e70b5a1eda37dc2ff07820f5a378c07900f60aaa374c9f110fe26d2372ca191452137451642e380fa0b8a1e3c18f054d05060a083c68d8b09ec14642e385c6009a361c6c30fa204ac49046c3823e04843f746bd873e116235ac259094d) (ReplayFast.packedGroup 6 0x103c217489d868e0cfc3de46438c12064c0cb86428c6f0be431b489b9022131244ac0a11509222e023816691070efc262445588aa12da18dc31b06cd21be082886e90fb107c0c484008117022c05c487b926a0494412487781fa0fd243ac92107a91ade02686b690e71084217486b90d602e2437c0fd004d21b624d8499017105164ee827b134e0a5454e81450f9206a60d487a6908f039c08447af84f60a54087479b84821f9a3c5c10304821f9c1ea45f1832e0206040878a871b11ec00542b98f360ae207ac0f5061e009a1c5c7db09410e261c5838d07120e1c453438d944a0e3445545dd8be217741c3838d0f5d0e2e4568a370716289a06cc0d900d516ae076884689ab17fc14742b985720a542d5892316e2135413881ac90d706a4219479b8b561df6206877c8b570ae43cd82950b562dc213acb31082609d239cc0d5012517262e4873880f3172403c433b8b920cea3f3c5c90fcd01862e480608f8717243e1479d8b921e722e0c5c90b8116de2e485b690d3172457843f58b920fd22f9c5c90be5098e2e482628b5317242d448678b922bd23b3c5c90ecd1c862e487208f9317243e4473d8b921cf237ec5c90df90b8e2e482e28b3317242cc46378b9218da13ac5c904e91a3e2e4868e86ff17241bf48658b922dd2431c5c916fd21862e48b3a8a7f172429f42fb8b920bea427c5c9126121162e48ae0904f172457644978b92125a136c5c904d9166e2e4859a8173172405c40278b92009a408c5c91519161e20687d10b0e0ffa407c29504de075c40747d788221f5a407c89f041e2b0c16c45cf8042173a406ca6114ae0fc44b0480b812a250402183d6900f0f843d5c40d085917be20684e88a2b172428a438f8bde0e3c259477d96ce12ec15c85df09de201c1fd897108f2094a27dc4fb08511de62e4877c8d3b05f40ab81aa8bef172407f869c8be31de43d545c98b9217dc5c185f09007040c57584c307a9200608183d686f70fbc1bd43d982060f621e4c27b07911ffe08187fd87ae130c1464733877e2a3a19dc7210f3905ce0b98859067629b20b9c73302e621320a8c18d1572255a0a7c4bb07c62b9a0a6c14d02a2053c475414d8f12053444b40c38902062a03cc079130100c64d588bd00622442060c0c1115a033c45140c18182030c50047f786be14e23fac22111351e1e18c847d0629033606780cc8eaf05b40bb898c819b03344bb45d38ba6269239cca8d07ad0e9643d875710fa0e344a540c781b60b4413c40c58866060c216407b890e01ea036c06d103d013e063804f047a0e9455540a7814e1e22030c4eb0e7213b2016c02d018a04ac030448989121e1a3f3c4c307820f0c1bf8aea8af715ec4ce47e18c7a1cac1ee87608fbb12f426084628fb7029405a81aa8a87021c2a18abc8a8b151444c814d11151f6600688ca8037006c0834065866a01923e3c8ef09ea24923e2c7c512f212b44d647c5895e12ac4be4277966a0fea130cb7d04ed05ce19f8260800705cc00145cd875a251a15fc1570b9903c615f80f0884b0a0421242658182099227ec0c709f9150617085408a4314841064185820e042c0258b06810703040c280828f87040407d83f48b0b120400541c7838e12ec55241a384e2068c16c436d86da16141b54549830615223d9c197015d1ec615f82a88f070ecc251477f87c22c2a3bec1d30b8112363d48a8b05491226244877f091a1e0a244c48909161df23c3c7810f0e121c3c2407380e6207a39bc98b127a04944164305860a12c2288c3d10e6d01fe03f851110e9043602583d1153e04323d6c14316891ea612a81f088e7061c161405d86e20174239479d8f3a13b23d3c27105b11e960b184e7031e0ecc0a184208f47139c1d986b48f3f132c208849909d11e7616a82d30e7213aa3bcc83d071220ea3abc87b127d1cde02589ef063101fe03f8511124e089c496422380fe088c37446c3955a0cb22ffc011004204222fdc0a315b1165601285950f2517ce07f80f907e9179e3f780e702c517861d183228bbf132c27641d982c6010c0b0407580ea07622edc0e70291174e44c838b132917464d1838b112d1736073817d0291023e021808e8b8f2ab419745c38e5e1cdc3bd453d88f614f22e0caf5088516fe07f85688b7b110c260828e861f0c3c1eb45bb886a2d7a2dcc0230026041a02dc07d00b6095c53445b780fa0eac58d45a58b4a229444e8221114116ce49a88ff024220922d3c4050ebd144e2d385128b63121c23584b08b5f063c20f45ab82fa1b140738b528b53096458f451b821616b2204c2930812146c0f545a58b4a27cc11289bc8b4b089c11189b68ad309ec147454185d60f5a124c24903e1116e05b81f088af115c22f84c488ab115422d4535802601aa02bc05701b202e21bec16f04761552131c2e70a6907a622581e884a7094c1d6877906fa009423d821c833b098c163816f033914f623c8b2c8a4306ec1074513930e1f9c09489188a231444112822110ed144643982231251143622e83b104ae209c199450b8b62208227bc869120d13ce279890f071621ba279c38d070e21b226ac1450f35129e155818705490fce020806a84c30d0419b884284bb09cc10742418206238a109c3df086504be1ef83d4815f236c4954015802a27742e9407b86e217441f94015802a02ac00f807b0665)) (q (ReplayFast.packedGroup 6 0x26ac1a0899e84531f1c095887e828b05141a2835b069e0d5441e422184fa1f520eac4f309ee24120d3c7fb103a08844094145868a05141a8834910b10516421835714b903fe07f8295034e242c14840ff852a069c0a280ff15861e9c03541a787ba0a5c36283dd170605141ec83dd03aa0a5c21c83e7086e0a1c55f81a702b608a20d3c14505fa0f641ee81d5052e10e41f3892515fe069c21787a51646254c558843d0c561ca439b4439848215743ff41d587ba2e0c0a283dd03aa0a5c55f82fd086e08c42414437852e07020eac14507ba0a5c1ec83e703aa1ffa1eec3dd07b319d41ec847d0ed10f661ec8145086e14bc14a891b0f361caa21bc78b06250f660a283d90e99109622185bd087210dc2fb4345907e0d141a5834d10b90d1642a835315010bf61a2814505fa0f74212829703a90bf633a8345028a11dc3a6810310060bf41ea4345868a05141ee82970ffe109624783e687bb05141f587e707d90d1633a82950cc21caa0a2c29502890c5e27a87d483930bcc0e484610df6176a17ec3c1009a11e418b42f384f62d1446885da857f0afc21942cd8c5a189c1dc862884fb25341a68942828b245c0a2863d04e2035c16c425d8c6619141db863083ab134c26c84bd07a20a320a2c917101e0514145829113ba09f4082892903aa0bf4234825d0905075648b82cd028a0a2c26183d307c20a4408284c1101e083c13984430ec21caa0a2c917028a2774139891503aa08320f9c12112650756139895503a209ec22a87a8828b245c0a2804d13ba075440789dd122e051402681f30a2a120a0f9c3d1051a2774347855d05fe120a0a2c9171262203c48b87fd020a07740e8814506e60d143984145922e074416687fd020a277449481dd079a0a1c4078877028a083413482f3152a1cc20a2c1d107ba0a1c0f982d90556051415f43dd843a028c05980b708490d1654a830182e61c9a117c22f0b150b360e08917059a0d141f681dd03b607441808955030206b404e892907ba0b8409b872687bb245c166830112aa06040d6809d122a2d441a2c7af059b208449682cd0fc207742e183dd10ba1c9c29c83448ec31d843984821922e24b426b81db03a224e44ee892905c2208249cc917125a24c64ee891507a507560ea82ff125124b61f682cd859a245a3b0ca9502e50f7639383dd0ec124ae54d82d892531a3c4944633876a0eec319490b840226d416c483f94be29641ac883e904304dc39547af92a623ca122ca1f12720a4c4ea423f847e091412189f68ec3297c3b0885c8f370c5417081368ec30d34540443b814602cc0d642f3887611944f282f286e708343d482d282e70dcc0b9473189062d1c1ca46b183ea2d62238ca8913fe11c453e4661921619841ac834b10411986415834d145518f601f806b020a0a4221ec6b1087915761e882fd0f350f763b083dd0c79145648a83d307aa0bf407e86610a290b362ae82cc8e531cc4394455d87c219d2166c297059a136221ec82b147a0d0451942cd859a277448a87af17060a5c13d81c10d8a2a742ae81db03a203f41e885db1232120c1bc83fb072a2254046432393ba09ec3628323098210ec21e892990de0a32493cab116322bda48bc9170e99063655c818d09d9245e5c1874a8eef193c3bb81950d0919c631e8761032a19c22e4c24d0941078618381e116aa0a242e4490f946a275c2258a42920f1ac4483490b947a20941a98a2686470f3426242df92d625b416f832291df095c27545c983aa1722400c59b09891f262068b2e8f3719841464693832a1a4a062c0c503551c5e2fd88448ce7022405c417f956e06340bf842e8c831e6c4004621956210ba303c6070c82188438b46618986245a2f5c881121d166e25e85ea8b2b0904477452f8482166a063c24b018d0e061e0838083cf014c0f3407580aa01d2212c9dd0f9103c605980f087270074212425b836a14ba111c25b04450df600885948197032c1be419d81960672069c0d30725181e3308607033219ca483ca2b14660cdc51e47e78206242c12082950fce123c483492591d2046c13f828c828b09ec55481449243064c592491d894e2d022f5c4c30bd61f4246ec82702c1226e265889a8fcf1f9c1c088dc86ef06b406b8455041905160a283770905226e1fa889a9237076c0258290923321bc1bf8290922f09f4437830f0d1d21de2658915052a269c14684c503b621da48ac29509860f0c1e0851491cb0c2417c886f102204ba1e2c43b064e0bdc1e288e4921f10343cf8b2f093621a2483c295157e09bc24145bb898209f413f82fb16f107860f085ba83bf077c2dd48f9853a148224ac495096d23ce13981bb841e08340dd825505a523be08187ff051a237e18482f90d1d237646e81db03a2236a46ec28b052203fc34748db8bee1a3c14648d7864e0d9a46ac3f508cd11ce13d81c111aa11cc54e48d584f607040de82a491a302cc10e86fa89ab09f426a46fb856e240213bc4b904ed166e08186fb10060f541e1859a8bd7103414f84ec88d30bfc13e886e86e70dcc23485eb10711ac63588825068e28ba2aec0b3056e1572467c37f0ad1233605181ef0a5909de25f840d04ee17ba465c0a504f1230e0748108915710d429182e116b122860ee88a0914f077c0e98026914b2c5438484429143005444fc4430b7a10dc21c886e881f) (ReplayFast.packedGroup 6 0xa9c15582ad04221d4c4ce859d0b4615f42a986ed0e0619344908682834701cc14c81170912099c161824708fe228423e81a304d60abc14a865c84d72674182859f09f212cc34b83b70d35068e32586a703461a02123c11704f60b0c0ee84d5091a086e16181dd09aa15a413d808b16f212fc25c847f08c2211c01e8246822f0b0c0ee856904f6022c23e8b5508fe012c3aa81ef05fe2cac08b83cf06de1194052806b0435099e045807305321c4a0ebc36306ba09ac104408f83ae15a413d808b123a0aac0518267090208cc0ad808e852b0a5430e81a30d210a5615785e90af6167c0c984f90966185a0d1c193071d0686045827b0ad2002c0d081ef034601a41738465052a1e0c21842e793ba15a42f9827b064e0ca42fb8431078e0e4a0d1c08b04f615a40d0820905ce068c1b5843107920ca421040678bfe2d144238067048f082412382e70549045e14a871513ca1e0c579811683df07bc127891c83ab07542ee812107490b9e2a78adc85af133417342d5906e291c1a68a4c85a30a643a642c380e60a643b442bd816e0a2c59e421b85c2022c4ee82b908ae0fd419681cd0436232c10442bb83da082203fc07f024217f2057c193015d08a611483170f810ae64ee886f119d0a361f6878a821f0d4c1ac8a4480e709ec0e081d10d8a01cc045828d0342043c54e84730f5a04f405b8872852b02dc2948b008523040c3a6426b88ca1c74135428d80e609ec087800a851702dc51842878a122b2a13cc0a3014a1292135c24d04f1092641b8a4d0682292a0edc20f0492082a0e4c4890f021c8c2f2870080e701cc13d81c90381031606284328393076c3628847039103ae0ca81930e3501ce0e081db03a201cc1358287051a277440880ea850f130c14383d484d7070403983e3033f07743b440eb90de0be41e9407380e60a44045854f014609ec0e082a5021e074410e407380e613640cf807304f61b140e081db021e0f84075407384f61b140e081db021e01cc075c10901ce2a72039c1c103b627740e8881100e61b1443781dd07a60b8409b872e80e70fac03982950c5d01ce13d81c103a2043c045807308e609ac10688cd091901ce0e081dd0e4e01cc36283d104f6022c14583c7120e0b0c558824b119901ce13d86c501d6043c04582bb00e60a5415c42bb8bf611ca15cc7070de60abc39d42958d8a0f44330428b8d8a0f4448386c501fa27740e081d110de09ec087808b05d22ab457984cd08be045c0d1820c833f27740cf827b021d067e0cf828b09b21d32145c3e7033f022c0d7829504f60704362847303ba03ac051863d051613640cf428b811609ec23981c1014618f413581d1051612341064295811609ec0e086c508e607440ee80fd10de02cc05b8117052a0de42414295883e2bca145c32309920fb2117c0b71195068e05980a104f1045e0a48b0881d703b408b82a6811b190c311408b811a0a544ee808b035203ac57f87d70e4103ae15c808c8117277404680ff0a9a0a5414581d103ba076c07584cb124a022c49488db07d20b5c479837304d209c41688a9b033f144c324408b852a03ac04684cb0516277407f854d045e16540d183e905aa067c17982bb057a022a16ac27316421254390422f852a023407584bd051a132c14581d703a207744ee80ff05ae23cc241837304d209c41688375045d0b4639080b90b920b540c184ee81d7023414a828b03a2076c0ee89dd01fe15343ce82d1004e24a446d868f07d20b5c14688c301d610fc1b5832908ae1c84138820c85a3023414a89dd0f3a0a2c0eb81d101fe153401182f10b2a068c1f4833b064a0d9417b826303960a1c0b382d1092a0bce14581d703ba120a178c2f1011a15343a642f1852a03fc04689dd05160b5c3ce82bd05760be41788b0311ae0bcc495841b09d223cc25042f384e20cec192836685e303fc011808d052a27740ed81dd03ae0744143889b14e623cc117848285af01a4100892b0e420b4a0cfc1a305aa0b4c1348201033d08be17b822e811b0a2c04680ff03a2277416b829515221d3216bc0ff11ca24544a8408d852a0234362408b85ee0d941d4832501160e52046c28b03ae002c14a808d16422bec0c082730516277414381db03a203fc16b84bb097e204446142d7835a10ec1bb80690a41023614581d700160232117c22f0729023614581db011a042407382870393075c54e408d93ba0a2c0e8829501fe245407e891905f20f4c17980fd13ba0a2c0e88295123203fc17c8915068a0a1c0ee81d703b60f6c1f184cd0392220c178849d09120fec16b84030a922254156808d05fa1a941a784e30b3e168427c856d0ef60d4433887c486a30a2c0ee84b113a61dd4213867e8393133414381c885e703f44ee828b03a20a5448c80ff03ba075c17983c509050bce14581d103ae0bca16bc2d7120210ec10e434f8d0a1ddc0408748868b0d1414581d70015067e0cf80b9064a0daa1a4c82b1312049449d4345852a0a2c0e881db13ba0d1449481dd0e950d16145820113ba0a1c0ed80ff0046042448a82f906922c2c1a28368869303fc14581db0046042417c89dd122a080414383e306ce0d1619382ed099a1312145c0ff052a0a2c25e84d313ba16ec3b44291807e01ac01e829080fb01f403b83890bc501b6036892e85fb0e5424087310b150a5e1f8885284fb)))) (q (q (q (ReplayFast.packedGroup 6 0xcec3be80d7053a07743f886c884ab06ac20682550146029406b81ef068909560c0877d1102103412a835b0b5109560c0835104aa103457b80450efa0a742f784bb07f60ea419443518bde12ec3e8877d11020d4405c41ab8efa220406d83570302213c1b285ef0d7a06aa1b2c1810efa10341adc3ad110e06aa1abc0db081a13b427784bb049a0fec1d68342867711dc3be840d06760ffc1fd84bb04b217bc0a1838a869f056438b433b86761df42f784bb0fa20d441a78b6316050d460a187da869f103419d8af7068f0114367433b88ee0eb419d84a0868b01143be88f88687220420680790b522ce43e8433b8146096425d87d10efa02cc0a181aa86530bf43b7432589922a82191c3e516150c6618c839f074e299a18cca65074229da18bc7eb062b047c3e6430b868e0b0a146c18108761e54290424986961ee20adc249051a29241a388328087010c073815b020d0c1e4138259881a17bc12c84ec85fb0bf43c8430593ce2a1c2268a6c860327a42258a6e85fb1d6c48742f7869a0b0a179c35905850ae643e8418847b0fbc1c141c1844e08f42568082805f00bc2af82b8821300f402281068093042c08480490381030e061839485e3039417142e9808a042a068c0d102c50b9e24e8a4283630a640d8419589920faa046c19501190b8e1e8870885af011436342d5808a1b22169c6bb08d61b9a0e4c00b035d029e1e5831880ff01fc05381c885a3004447642cf808a1b5a13ec27d059e0d1c19f87ec859f26641ac87ea859b003400f831485970fbc20c42c9886a132435842c3808a1ae20b2c4bb02ca134215fc9d113921fe44e684fd1375059615f83cb07c612ec550850909861b0c0d7816502fa197c18042bf89762a840d7847f00150276006809c84fb09f43f9419f8bce059a0cac609033e065438c42bd8f860f5a15cc397070e0ef214cc1810306255a14ac50904f226bc25242918c0a18e2087c2d5021e20cc1a5882e851f1fa41ac8990851b0d6419f88308513184430783710c29092e1258aa2850b23ac3f68121123d09fe198832f014a14d213dc6cd0da2122c36541ef83de2bda0a6c14d12b2053444488d88117199c0458676806300c44a6426d832619ba135c6050851029e3c480a7044e23da133c5b90a81097629b85aa843316e41c0401984320062123c6370ecd024e2db8092848301242c68106843716440f141d1877e09dc40041c5808a1aba0dfc273096e1fc43d182d2803b004400e414f829e2a9207ac38101e9068602281be833f0b14321401d803a1de2082c26d0b320b4a03ec90700f9040e42f8125129d03f6229807382e60d9c39340678b9e0712022c0670a9a1d3402289dd04f6019c039810501fa226c0e8840b079e2d543b44073833e15a2022c04505322c8c03340458ed211f40228073020601140d042118ac60db20f7c7510941027604e806a83bb10f439341a1833e07020c5c5d11321040e0228b2281270eb4274408b87760edc3354071910a234c3c44045808a01c414c829080e30a6404580710532067a038c299008a01c4147827f0e9a0a64081828c80e3011403388e304f615a420e81d103fe024c47a84b7054a125c038873c802f231c00b4045808a0a64045c47f0ed102060f887a911dd011614c876908ee0b4424182990126041407e828505120114045806713ba219c2e083cf07a20c1c2628539031606bc3f080810e5607743cc81a10685062e0c5888f0f560f442e041dd8c2e18d430585f10c8d02060d78080831710b415f8ae2812707742414045808a1ce40c58093012a0824051801103e107760ee856881d7060427640818d2a199438580eb0101078608f87ca83af097416641c9814e23c20d1c1990345040e120864102060be446f837f051d068e0c98654834306640c9867882670ecc216411791921f02075c62501d61992033c06708ee0b0a07cc0b3043a129a047c19909f5019e03982990ee201cc14c82c304ce019c3da808f08fa11fc07c84890eb209ec3a981a309c216742d1857d0aa60b24354869b0dda159410883710556050c35140f9858607742df89dd0ad203e44338b7908fe09ec04581a103de075a047c2c300ce1ed403982990eb201cc14c8067011e0b0c0ee89dd0ad209ec212811705e20b5c2fb4117811601cc14c82c303ba277413380670f6a023c2128489093a045c09981a3855e1bda099c1dd0b7e15a407c87b504f60a6423e837d0e8e09ac24687ad05c60b8423588910e6a1c941b8872c822f1c040e486a7055e0b3a047c2c303ba1ed413d80730532022c23e8b5508fe1e4c0058b45057a1eb409e83eb0ac1019e4ee82c303ba019c04781e100e60a643ac408f84ce01cc14c80670c9e1a140c987850e0a0b0c0ee856901ee045c39d84890f0211ac1c786ab011e084423a857f0b0615f428e85730aa61624228844f059616c4149833d0265019e4ee82c303ba068c03381e1860e227a033c1a300ce0b0c13381dd0ad209ec039829909aa091c246830b0435019e16181dd0ad209ec4ee8073011611fc0f081ef00cd068e13382c303ba15a413d808b00e60a6408b84890346012c12382ff061a2cac15c82f105ce0ba415786f30cba11ac14a42e989c209ac2d1846b0aa60ba2173c1c90b8a0b9a178c219011d0ba631786f3124219a2173c64b0e0224843404247908e) (ReplayFast.packedGroup 6 0x1b2202bc01d0822104c59983e5013a01740f0805680bb017459983e51646080c027801d07c201145588b550d91017659983e50586013c01d8b230406017405480450d19017602e807b06960cdc45d89cb044e284203dc25504ee0cfc45a82271389017602e8067067228244e182271165019e50989cf044e22f202ec8b7141a089c4e3404f96660f9403d803b01522ccc1f2807d07c21e4c189805d00f6072c051821d0176131c0238adb01aa052c166801d153e2b1c022810d00a6230441a842b08220b0c26d8423022e09f4027844111ba082414f806702b611140b7819b0a4e14ac27f856f0a8e00b404a81a708da031c163825f0561031e40d833f102d02560ce8289103101ee02e807d16660f94022810d07c22a7c00e842b04e6057a02ecb33003a0f941f0807d153e2b1c41a842b0822104c20180a900a602540518a9f02922504166831308ee01140868793058606a4263805d00ae2c8c10181fd11560874063807b0d121a841db814c818f1694365846b0d99017602e82c2812b2ccc1f283e100fa0b3400e8411082602e402984c701e101f6599804507c2042202ec0450216013c30d401d84b211f40638b3302a21d4457b83e505860f84054804500fa00740b98b570762007c00989ef10d2025430d81d50d7d00760548259018e00743a8821d1646131c23b8b3315ee12141f282c300a606a4022803b040a080c5aa8443097e1304230813501d61a6402e869e81d7169436e846b03cd031e12c8b231666131c23b815109da1d441f283e10152014c022842f01d6031c0d9847d021a06840fa80670f3e093c422807e8343110410440a78d6e082405381a084b3096459942779382089c458427380a6061c0b3814880f71964329865b00f6195a133c7df07e220ea12cc3e105a9024e04982c284ab282c19f8a06849305cc16140a996660f8423f82d480df01bc05482490f7901be03787c0838f071c040422594e20682111c46b0585086e1db82c283d7090c15981ea841f112c0f34155968614940aa4179813e1b5208ac1790229045e08b889d0ba9020602286de80cf019c04041598dd205643fa88a281fb244407e885883db07b4182420d96d213b20f8c94503cd07b61808449088e277a017c9f913fa27ec017881283cf011436c400d853600320f1c1fd0355013e00b822904fa0d6419f83150f75006e00d804e8163006c05840cb8036032a0e1c01b03cd002600d8008837f006c28741bb8036155208ac01b0229027e04f85b483130a2c2d74187830e06244ab41ad80321bf20d4c0450da505663748223044a26e209bc353058504be586812f02b209bc09b8765046504de1378b0b01ae04dc4a98b2308f600fc0fb8361093a0bf43b681a9140a12bc51f41a9895612b4500415989a612f4097815915c904de0978b0d09a612f45858953058a06cc5158ae504de05644578035026d056601d8a910f6e056411682aa826f280c10f88af026e1ea40e181f7046504de06b87910a5a08e4548857902961eda097c95304de06ea082c137058501f60298b80803701142e54011808a1aca006c27312462bec59082b7001a11dc23d84b7001606b43ca8687041a083c0f6845d03c6241c1b382c2801b11dc3648273096e1c4459082b7056a248c00881bf07be04bc248800d10d5004613984b703522c8415b82b50a5a143400d809d00d60414008849103e1006e13984b708f211ec0d4847716420adc479820f0922086c03e8104801b003400d424d845a0aa2068cac301a201aa00bc0170509092e4f389d906a620120a2c02716f6041a00cc019001504de09b8539028909161978331004a116a11bc267065901864278060846b2b0c1eb421380d601041eb4133887a0b0a097c2130fe204bc1ef8133077e2b32075c41301d61d0a0f0c24d0495012607381570091068e14c865e832f068c300860d032e184a0d1c1a30d2619420eec01706b20d2c0f087b883a307441cb858083a326641ce89a2809b01340d041b7846e06dc58b4185830a05643ed41ab886a036a0c2c17d069d029e17280a682e305c41fc401d8042007207ec1211299036e26488ab0885026e59182e680df24441a6890880a7103404d805300de2bcc1c88b0280a7014c26581d100df01bc1a3409b80a617ac029809b086a0114265859b1106042a04dc40d11ce011402987ab0f920b8c04d859b020e042c01e83bf01f9026e2f5805280df014c3cf888109961eac1f2871f060e166c36187c90936026c05c80d7108a10342ef80db100e01bc0a88b23008a061413b858708ce0a840fa823300ff01fc3454185900e0114084c47d0d9101fe03f861a81b7036c38f409b8532103a029c0530e3d024e33d846b0cf9014e440840d00a6026c0d281570fa20ffc25d825901260c1a04dc053008a10344738185081a026c25d83fb0752014c037804511ce04243be829d02160b8c1ef817b920e0b0a04dc0450efa09642f787db16961282037c80705d1016e0228b4a80a701145a5833b04aa077420684ed09760fec1d481ab081a13bc27684bb07f60eb41a182350efa1f440be805b01da255c02283ef069e0a7402982450dfd014e3c880530182136c21182ef126a21e4497839b00de05ec04d42ef8f22014c060842305de198c37f42ef82f20e8c2fc82ee83bb095420684ed09760fec1d48957008a)) (q (ReplayFast.packedGroup 6 0x19c49a40038102035c0018a91023a1d3c03583f3126a23fc0098a27024628e41f0803f145e0654197403f829228f2001c00d01ae06bc284870f0cbe21240a58079030624d44ae8a3b0006057401d88ff024628e40d98361144e28bc16e83a303360fdc2ac40038102035c4568003005200d4019806b144e26fc1b1835f03ee28f426b8a2f041e1e42001c081001a22b4424893500a2197c0c08a1d030628ec28480d70e1e01e44ae8169035e052c075803f0f2207dc0fd8a3d137e280406081dd1576036c11d80030106140c51f89f5095206ec14a845d0b9a0bd201fc08109b2003442489350cbe060450e82930486142406b870f00f225740718183147606cc5138155137e080401f80c106c203c451741558526070c16d82dd126e28ba0a1c05f025621ec033c8e911fd00c60338030826b051c2f640af95320a2202ec00d00a6042402e811504fa08541d585670495023e05786e1001a020430d80f70326016c00e81af011e04d40408ad1003a050c0bc878c828711f43754135801a020400e86d500b603dc0d7808f15a2186c0c981470f19023e09a8081003a1b5430d87970dba020400e86d5098e051c57c808f0ad60ab427c84eb090a06e4040801d04aa1b5209ac251010102be057847d0dad031600687db0306050a057c155015e04d4006808107c210cc06280d7020904d6057813482ab02040578325026b003436a87970d82018c13585710aa600340088b430d5d03de0068010815f003400881c501ee011436a80af08061fc2057c0af0c3503de04083e30f66100c202802d036204d407b81548047164c54a832d00260bac54b8023005d01c6038813b0292027e2a2887080f72c8c040400d810200340408045037a1b0403d83230daa1b741dc86db013e079c2438aa70536131c24e8a3e837b11f4167409f8f7e020203dc081013e2c2c03d83e68097012c3c3412f817a019204fc0810536027a00ac015010103fe4a98080813f02043df8b0b025e0f8c07f877f001a06f418686dd0daa027c0dc8a3c837b02040068b0b07c603fc3df877f0dba1b541698147147904be040829b046a0b640408aa709762c2c1f182710152020455384bb07ae02041348aa7097a09bc378829b0f7e04bc58583e301fe16e416881db0482229c0de80e7055508d60408aa709760a6c3df812f16160f8c3bf8a9b066208d40bd426f81021efc14d812f0efe09bc586828d15c9099e4e289cf02e6272a011ca95065a04dc011827284bf005c14b82b4825f020414d812e84130824179814d02de20e2104c2b7108605cc42641378412098c13382bb026e097c3f142bb94aa0fc44af426785e60534133426384c60bcc0a6884084c7215c09b8a5a8413082440682f704c50ade17b815b14a504be040877f025e002a15aca5b150604dc42b42a982120452099c539026506a60d482a914650ace29c8a1905ee287214bc2970c7d0ac64a4815b12990aa61798a2e853b055c0d740f981f22d1214bc4050c710a3e26c808085132a540d1418f831e050a142c2cb147509f60598550841b298c10682ca84f70f340ab81cb005d07ce0ad81f311f906a60d4830b02de20920d4c1a9105509de26084bd08c60ec43d04141822a29fc0a042758212050207cc0f910b509ce0be885a84c7258c54183f114f5098649a8a390252049c4128ac31309097e42883f110ad09664d489a307e2256212ac1470961085e10b87b080ef01dc339424b845a058a10ac5d70551072e0e58a3683c3039c42d409b9206026c47d853911fa05bc47f409b829a23fa03dc1e1008a01ec02281e10d9e00743df86cb0536085413d86cd0446026a110c0450c35085602281e106461b3a104c85f052e1f920f7c1ef133226ac18587ec83df07bc0ad816f0fe507be3f582f3133d07ae00b822905e605bc18b41e18efe02020eec8ad1402089c4df41d3926a047c4c241cb94760fc44ae401596ba10d426484c505fe0c4400a8864821b043443041c183a60aea0dcc22303cd06c602983d48353056c51e419587d6065426941a78306298a0d1c053005d068619a846e833b0cd4190419b866a0c7a0b9c337058505be19f82c282bf0cf4161415b86820b0a0a8c355058505361a582c282930ce4161414787760b0a0a1c3ef084105061fe81a8822f0ffc0d44115880206a2089c4170351043e20a81a8821b051c0d44109828606a2078c3a3022903ae00e81a281b700cc0e040d5803a06c2063c05b03dd0036022800c81531d3c1eb4095801e098a03ec74f07ae0f9a03dc4770d9101be599808080c70ed4161405d8fa606a202bc1410351014e1df81a8809f06e410a4037857a1312017c3fb035100b62fa81a8803f11641ce8318803b2ccc1f282c3009e015c0b9805d00ae013c599801d0856104420983e505860f840548053008a136c2118ab1152a165c5698445004a007c01189ef164601bc03d8b5500c607d4273886d0936043c13080bb043a05240a5807d005a00dc01783530696206c12587ed0f9e1d5c163829303d500be110802f022625cc28c8808805b00b411089950812276a016c28f02de066c29384ff0ade00b42368815095e20f203ec229002e07741ac834b0fd101ee0548b3307ca007403e8ab10b2e007c13a848280bb007402b804f16660f9416183e1008a05cc558859705da2c8c0fc81ff01b6) (ReplayFast.packedGroup 6 0x2782009c47f002600740c9401388ee014421a8097016e10ac009814f004602b2009c001012e02dc0988035005605fc23f8045086a06440d2801316b206641278b55009602f2009c00108fa00d4015847f008a004c4f7809100f2066c127807e80f3000423e8035008a10d404b81f50882022c2318a95090a18640ea80790dea139439f40bd81a601fa05bc47f0325026e15887d480f712641d780d880db007410680ca800703dc001812d04d901a654a8adf00bf04dc08b40018002009608d80ef157203b4153400181ee03fc0f3807b008a1b840008477008a1b7402f8069000201ec23b80250ebe1be42458223055e28840dc8a4280bf011414780850d8d000602286c90c760a3c042805f09b603fc0128045013604a40d7833100021444561817a80030004147808502520cc426d801103e6016c0c0806d036606c4372406d905201b426e882c813703fc1478085016e09fc000809b1466053405e409b851e02140b7817312762624515811f07a2026a05ec28f1266288c4c183d1023e23f205bc045051e02142d685110a1600040a6834880d3051c000405f808a01ec3704025832a017c14780bd003a009413f833102ba0acc40f4025808a017c034861b008a0a3c03380250216007428d806d02560682034c28f00ce011403486ad0d960074368805f017a054c3c88133016e112c49d4133804a0a3c03380bd003a04cc49941538076011454581f703f60564119868a826700ec50d88a9025606844c1811f02a6180a05bc6cb0c36113408f84df01ed01a6022828f00ce009408580bd0135017e022828f00ce007436886ad055e01e2012c05f0266065414780bd00be00940bd80bd0c41009602f828f0002065405e801d041200940ae8330804b0a3c00081a5032a02f40348209097a0cbc1988245004a02dc296820b054a08c410e405f851e02f401d8067008a017c0d9819e80bf0a3c05e819504fe00ec0338045033e069400081b100bd06561478067017a06520d8c173029a28ca02fc05f051e02f40d8816f145504ce1478067017a065409941b982ba163a0c7c15d031d06c651183f3104506be0958006835702d442d408b812e148a031c08b00c6051c3364135826a1d8a0d4c3af09861b0a046c16305420206119800a803b0074040400d801a02320c3c187010106860068ad6831300340c4419d801a1c3a0a2c00d028903ae00680eb0101066e0d58080830b00340c24197801a065a0b2c081001a059206ac081001a03520ccc2c90101064e00681c88303003414a40c7818e02020bcc299010105d6006825c82e300342d5415d801a0a2a0abc927010105560068606829f00343ed4149801a1a720a1c14f010104e65a7808082632a84040412f801a197a096c00d0c0904ae006854e825300342844127801a1762091c49f010104565b280808223003437140f1801a2dea072cb5d0101038e0068b6e81bf003458440d995ee0202065c957010103065688080817b0f9404040bb89a2020204cc4cf0101025e2648080810b0f8c0404079801a1c3203ac00d035d01a6269808080cf0f8404040658b4e1dca02bc76b080a1d72028cacf0101012601982270a6613c40e7403f810213240fc81ff08fe148c5aa803906ba0c9c5494039801a08ba01ac0810406078a015c08103f207fc0d54011801a0a1a004c00d0539001e0068a78800b08e403a400180020882001c00d0521000600188250002001454a81a8800b020400289850002001c00185b304c200241f0842b0092072c08b4009801a00144c28001000e000c2d9826107ce06bc28483cd04f6055c0d38114800f0044002c001008a000c4128131025621ec51c88ff05e203940bd8ac7152a03b429b81cb016a00b44f7832c800300340408045000620945488001000a142408e89350b6604a451c83e313de254c1994005800620940a1898480030114001882506ce0dac0008985025621ec17888fe800300340408a2f147a00042238a3f088a2a44591805b052900060408a9100060dac1f1802b145e0d9c51e882500120c0c0d085750a96155c2808001033a00140978065115a02ec0ba4001810228f4548800306d60f8c01580090342152c28085770a3e0d9c181814b145e2c8c4128099012e0e8c1ce8065147628dc00082cb000e04e44ae402b801a01140018825035e042c4c2812b11fd0026001836b06ce01144128009126a0bc447f812b002304744c240098102052c001836b07c601144128111024a16cc4c2815d13de0c6c4568385017a00ac560812e800702040228003007e004449a81d311fe00d4548806906c60f8c1b08b23147a0ba451387ef145e052c16e80df01ce257429e800900a207dc3c8844b00710146040895d05ba052c51e8b231522081c01c8445088e28fc12b84a5063a0eb40e58056807306842bb85750a3e155c0b885e10509002616e8a3d040207ec4df87910072112c0048575034100d60408045000600440e988ff007a00fc01a83e10fde042c07380d0806b0204022803b115a00fc001801103a623fc1f383d1144e00d41e6803d01b228043a780bb014a028404e893500a226145918a3d083e052451d8a2f066208dc54a84c9006e052c0d18389146e072c042839f053e140c0658a1c8023020400680450006261430f8a910daa0664008403f8006261451c8127025a))) (q (q (ReplayFast.packedGroup 6 0x3040228007000a03b409f80030546002c1eb804304420044009807904c6040a009c0010182025c098801b152a00242c2838d000e004c03285dd074a086c092818a8023000404b8131009600bc040400b8002025c05d80c1027e000c26080ed02620024165800715be0f44233806100220a5c01a40038002025c05d813101e2001c002803707a2222c29f4001800e00ac00b804b0016000c00b8001005e00ec00c8331000e0094014896712f2266444b8061004500a600b8001005e00ec00c8331000e05bc449896512ee03340198227095e01844b5825b047206d40db854304ca14c44ba8385132e094c4d04025800e1e3a00fc02f0076001c00f896712f2266444b802392de08e40da804903d1007e017803b000e05440a6816f1126263c4cd896512ee00cc11383d1095e018409d8083047225aa00ec02f0076001c4d5899f12f625a444c895b00aa057c0b98399019e26c44ca83d107e6018404f80a10c3e25cc55d8a63047214140b581be8033000400b8005014a0fcc0544001810a00141ea83d305f221d4000800b008a1bbc4314001802e0214037815d00321ad40004019800a02141e9806f02ba062400b80610fee163c0f8808500de05742c781c70016062400283d510ea005c1e980450dde00b403087f70286079c00981ed00ca0ee43ae400b802e001c078801d0082007c042824701760a0400c84b9009600bc03081cd011a08b4005401f802e00743fb80090b0a0e34003803b07e6059c03080a1014a0f44531806f04f2079c4a281ed0026086c032401d8012001400b83d3010a01f405080a514c6031c00283d3010a005c03e80a100120294531806104fe0e3413c81f1002e00141e9808507ae0024078803d01a2039c01785c100ad005e0028017003a011400f80510046171c0ab8a950a722c645588331050604dc05a815d048a216c151814b07ae010c005821f08fe015c13189ed13fe11c445f885f047e013a011c01f003a005c003801b07a2008c1658035052e00940084023803a007c00d83d1000e01440c680110441007e082801d802e001404280bb00de0f4c43a83d5097a0be41b680ab016a05740d681e101bd005e00e81a30752005c042836a802f00740d183a9002d0076004801d010a084200ecab10019005e004800d800e01fa004c007000a09d4005810900ba058c10b8113021e01da003c0050012003400b800700ce0214094833104920f4400e82750212049a00ec00700ce04a400481a7018e005c003808500ce003400481290662069c01a824907a205c42c2838d00260a5c0f380650436088c07e4007800a001a00bc005002e001e1e983d5000e008a00bc06700e90036002800d010a001c1e9400d81ae00145618212800b12ec26180e5026202ec04283cd000a002403a85c7022204f4097801a800b005c0068053097604c400282cb017602141e180e50986006c54a86c30356017a00bc00d00a612ec0988005059602ec1e6808501ca16141c6817104be075c09a8017080a004c10d875e801b12ec05d83cd010a00ec0b38031097602ec042800d00c2101c05980b5000a012c02d84a500a604c416584c30d860f04014837b003e05a425f80e5005e110c01d809300c6099c00e89e7142607b40584031808a023a014c3c100a6039411e80c2801b12ec05d808500760f340b38733000a130c06f4005897602ec1e680850262039425f805b031a0244045803b005e0184025844308ce02640b380950e66029408a807100d6024c01480c300c625344d589e714da22f45098911006229ec070816d017e00340f280048133130c0c382c1054d025625f84bb01220184233813100a6298c0634091897602ec04284c302ae01ec361408b897602ec04280e5049102261e8801080ff000c0f7407380a62a5403981a2806b01fc01a8a6b05e6212a03fca8310be056c53a4079935226cc0a6899280e70ebc54a82b8802f098c114401183d6004400b402b80ce10ca00ec2cb1366174c0094007800e0f5425d80ba8027004c3a0400785f200240038333156604e4094400785f20f3c184802b01d6035c022814900e6007407d807902720514003801880f3063c4314073838e0502000c8e1000101860fe800080a30264000404b840a000201fc1f9000100be101800080572cdc011c0091586041200ec075018a04e200dc3670491004e2028744802300440b782f30f7500463e0815b1219002604b800900ea011409880228013004c04b800902620b52004c01d00a204a4009809707ce006c008802b005e00245618026805f05941eb4011825200440c180eb00e6298c54a81a90551006e028801d0b0a0f9c0948b610796006c0c18a630551006e0288129003a16141f383cb16c2004c3ec859107a20e340a58097005e006c06a817900c2032c0c9808901c60a7c15080950465006e0008051025206740d98adf0026003c5b087d90b220f9c1e8811d012e11140d784a3015a231423283f5012a07e4014804700ae0afc01f809b1512293c42f8913142a29d40bb8121003500fe01a88b9141e036c53b403582de0c2c42b402b830a00ec013c0690491008e00986c8803b01140098051010a1b22009c051012e10d4022847f0026048c042847d03be01d4078801d114a2784011817d025d008e00081df08ee00fc0e082fb11ae009a00ec0e901e6) (ReplayFast.packedGroup 5 0x5bc4b34019802e0004007847d0182005402580110016001c4bc816f12ed004e000800f08fa001400483d7012e12040608015007601140018219061e218401083f3014608740088385000e004c283853b010e06dc446401380160004007847d000a00241eb8097002a01140018219061e218401088650022001c0098ab701ea043411e81d100c211142ad8ac501920b7a00bc00f08fa004401240158016003c000809708fa000c09880c1000e0052009c00b000a002400783d7000211f40608007014a0fcc00881ee80170014004800f07ae000404b847d09020c3c05d80c1008a000c10c800b0b2602ac052803910ca0fcc22b80a6801f002400080c1012e00141eb80130b260b84055800f11560c444328456801f000404b80bb0182001400483d70026164c05283f30006145c0578835152a002c0988007001e046442d801702aa096200bc0090006000404b81310182001c0eb806304520bcc02c4013800a000c0008097018204c400380130076202c23f801582aa07ba009c00500120f5c0018001012e03040988007002a11fc00787d9002601fa00ac019002a005c00080c1049e066a00cc00500120f5c00080970882089200ac00500120f5c00b80030002025c0608131000e066c00a803f0b4a01840cb81ee802f002c24140138002025c00280410a7e000403087a08017002c23c84770012000c000809701820114003800507ae11ec00785910fb2004c25b8491092608dc05c80dd0082018446a40138002030400184b5007e11943ee80f9015d002e23c8003001611ec4a0400b801200141eb40098006000404b80bb008a0f4400486ef007a006c00480010182011400185b9152a0cb42cb81a3016a0782004c0010182002c052874f0011002e0028001012e002c14180e908c212040608045000602ec2dc814102620aac115843507a208dc00d80610022007c00e40118006000404b813102a9002e000809701760304022800307a2041c01e800b046e006a005c003008a041c01e8009800203040228003012e02ec2dc83d10262006c54a807b0b2e04dc0394003800e000c0b080fb0021000e0008097017604c400580b502ea03040788009000e001409f800304ee0a7c030806d041a00441eb8167008e2184195803501120a5a008c001012e02ec0228003001609dc0308281026204041e881450656006a005c001012e04c4004800b002204fc09e8003053e01b2008c00b0002030404b81310012161405d800702c207640b180d107a2006c0348a6301420b041268b2c8017000406080970262002405d80070596002c0b081d901a20f44013400b8002025c09880090596)) (q (ReplayFast.packedGroup 1 0x3040064005800e028400480010182001410940078002030400a809d0002025c06080050012003c1eb800b08fa120402680070022005c00c801312ca) (ReplayFast.packedGroup 0 0x5ae000406080450006001c05a8237000a000c00080970262)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16200 : (runProg 6 (evenMask 217) (s16200,get4 s16200 0) p16200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h93 h94 h104 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s16200 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),(R (R Z7692 u28 28) u104 104),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2346 u110 110) u125 125),(R Z4734 u76 76)⟩,⟨⟨Z267,Z6920,Z267,Z267⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z7844 u104 104) u116 116),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 (R u118 Z2818 118) 126),(R Z5049 u60 60)⟩,⟨⟨Z484,(R Z7134 u28 28),Z484,Z484⟩,Z1749,Z3359,(R (R Z5501 u60 60) u91 91)⟩,⟨⟨(R u71 Z739 71),(R Z7445 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1922 u117 117),Z3806,(R Z5868 u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6840 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R Z7739 u28 28) u116 116),Z1077,Z1077⟩,(R Z2453 u107 107),(R (R Z4832 u50 50) u76 76)⟩,⟨⟨(R u71 Z320 71),(R Z6980 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1487 93),(R Z2874 u117 117),(R (R Z5282 u43 43) u107 107)⟩,⟨⟨Z548,Z7198,Z548,Z548⟩,Z1788,Z3446,(R Z5642 u50 50)⟩,⟨⟨Z788,Z7473,Z788,Z788⟩,(R u7 Z1993 7),Z3885,Z6716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z7766 u28 28) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u118 Z2605 118),(R (R Z4883 u50 50) u76 76)⟩,⟨⟨(R u7 Z337 7),Z7037,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u93 Z1595 93),(R u121 Z2962 121),(R (R (R Z5364 u26 26) u43 43) u107 107)⟩,⟨⟨Z632,(R Z7267 u104 104),Z632,Z632⟩,Z1825,Z3545,(R (R Z5718 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),Z7539,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2117 121),(R Z4240 u117 117),(R Z6746 u116 116)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6885,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1197,(R Z7815 u116 116),Z1197,Z1197⟩,(R Z2660 u116 116),(R Z4985 u50 50)⟩,⟨⟨(R u1 Z389 1),(R Z7072 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1689 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z5389 u26 26) u43 43) u107 107)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z7375 u116 116),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1853,Z3738,(R (R (R Z5800 u43 43) u60 60) u107 107)⟩,⟨⟨Z910,Z7615,Z910,Z910⟩,Z2280,(R Z4464 u60 60),Z6772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6816 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z7707 u104 104),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2425,(R Z4746 u76 76)⟩,⟨⟨Z287,(R Z6927 u104 104),Z287,Z287⟩,⟨Z1328,(R Z7852 u116 116),Z1328,Z1328⟩,Z2827,(R Z5197 u26 26)⟩,⟨⟨(R Z488 u76 76),(R Z7150 u116 116),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1753,Z3376,(R Z5602 u50 50)⟩,⟨⟨(R u71 Z746 71),(R (R Z7451 u28 28) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1928,Z3827,(R u58 Z6029 58)⟩⟩,⟨⟨⟨Z35,(R Z6845 u28 28),Z35,Z35⟩,⟨Z1103,(R Z7745 u28 28),Z1103,Z1103⟩,(R (R Z2480 u46 46) u64 64),(R Z4842 u76 76)⟩,⟨⟨(R u71 Z325 71),(R Z6994 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2878,(R (R Z5308 u60 60) u117 117)⟩,⟨⟨Z555,Z7204,Z555,Z555⟩,Z1797,Z3472,(R (R Z5677 u43 43) u107 107)⟩,⟨⟨Z804,(R Z7480 u104 104),Z804,Z804⟩,(R u71 Z2016 71),(R (R Z3992 u76 76) u91 91),Z6720⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6865,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z7777 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2620,(R (R (R Z4892 u50 50) u60 60) u76 76)⟩,⟨⟨(R u7 Z341 7),Z7050,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3046 121),(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨Z647,(R Z7276 u116 116),Z647,Z647⟩,Z1829,Z3611,(R Z5752 u60 60)⟩,⟨⟨(R u65 Z854 65),Z7549,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2131 u107 107),(R (R (R Z4278 u26 26) u43 43) u107 107),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6893,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1213 84),(R Z7823 u104 104),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2664 u116 116),(R Z5000 u60 60)⟩,⟨⟨(R u65 Z421 65),Z7076,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1698 65),(R (R Z3258 u125 125) u128 128),(R (R (R Z5404 u26 26) u50 50) u117 117)⟩,⟨⟨Z705,(R Z7409 u116 116),Z705,Z705⟩,(R Z1868 u116 116),Z3759,(R (R (R (R Z5805 u43 43) u50 50) u60 60) u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z7626 u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2291 u76 76) u107 107),Z4486,Z6785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z7716 u116 116),Z1023,Z1023⟩,Z2435,(R Z4776 u76 76)⟩,⟨⟨Z296,Z6938,Z296,Z296⟩,(R (R Z1340 u94 94) u122 122),Z2857,(R (R Z5220 u60 60) u91 91)⟩,⟨⟨Z493,(R (R Z7165 u104 104) u116 116),Z493,Z493⟩,Z1758,Z3385,(R (R (R Z5619 u43 43) u50 50) u107 107)⟩,⟨⟨Z758,(R Z7463 u104 104),Z758,Z758⟩,(R u118 Z1956 118),Z3861,(R u58 (R Z6409 u28 28) 58)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u118 Z1115 118),(R Z7751 u28 28),(R u118 Z1115 118),(R u118 Z1115 118)⟩,(R (R Z2505 u104 104) u128 128),(R Z4852 u76 76)⟩,⟨⟨(R u71 Z329 71),Z7009,(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1577 u29 29),(R (R Z2899 u54 54) u64 64),(R Z5340 u26 26)⟩,⟨⟨Z564,(R Z7249 u28 28),Z564,Z564⟩,(R Z1816 u107 107),Z3498,(R Z5698 u117 117)⟩,⟨⟨(R Z809 u76 76),(R Z7484 u116 116),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u71 Z2022 71),(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z6726 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6869 u104 104),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z7798 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2635 u49 49) u59 59),Z4924⟩,⟨⟨(R u71 Z361 71),Z7059,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1640,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5381 u26 26) u42 42)⟩,⟨⟨Z657,Z7295,Z657,Z657⟩,Z1833,Z3618,(R (R Z5772 u42 42) u60 60)⟩,⟨⟨(R u84 Z892 84),(R Z7564 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2177,(R Z4288 u26 26),Z6760⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6899 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1225 84),Z7827,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2735,(R (R (R Z5027 u43 43) u60 60) u107 107)⟩,⟨⟨(R u65 Z430 65),Z7083,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1704 65),Z3317,(R (R Z5417 u26 26) u60 60)⟩,⟨⟨(R u7 Z716 7),Z7420,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1879,Z3764,(R (R (R Z5814 u43 43) u60 60) u107 107)⟩,⟨⟨(R Z969 u91 91),(R Z7633 u28 28),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2310,(R (R (R Z4598 u43 43) u50 50) u107 107),Z6790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1054 93),(R Z7733 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z2448 u107 107),(R (R (R Z4789 u26 26) u42 42) u76 76)⟩,⟨⟨(R u7 Z315 7),(R Z6944 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1435 84),Z2868,(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z7192 u28 28),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1762,Z3425,Z5633⟩,⟨⟨Z777,(R Z7469 u104 104),Z777,Z777⟩,(R u7 Z1984 7),Z3880,(R (R u58 Z6693 58) u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6856,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R (R Z7759 u28 28) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2542 121),(R (R (R Z4869 u43 43) u76 76) u107 107)⟩,⟨⟨(R u71 Z333 71),Z7019,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u93 Z1583 93),(R u121 Z2955 121),(R (R (R Z5354 u26 26) u43 43) u107 107)⟩,⟨⟨Z621,(R Z7254 u28 28),Z621,Z621⟩,Z1821,Z3505,Z5706⟩,⟨⟨(R u1 Z823 1),(R Z7512 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2044,(R Z4060 u26 26),Z6740⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6876 u104 104) u116 116),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R Z7808 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2656,(R Z4933 u117 117)⟩,⟨⟨(R u71 Z366 71),(R Z7063 u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1658 u94 94) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z5385 u26 26) u43 43) u107 107)⟩,⟨⟨Z680,(R Z7302 u104 104),Z680,Z680⟩,Z1837,Z3644,(R (R Z5788 u42 42) u60 60)⟩,⟨⟨(R u84 Z903 84),(R Z7607 u104 104),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z2188 u110 110) u122 122),(R Z4342 u91 91),Z6766⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6907 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1232,(R Z7834 u104 104),Z1232,Z1232⟩,(R u126 (R u118 Z2812 118) 126),(R Z5040 u60 60)⟩,⟨⟨Z472,(R Z7128 u28 28),Z472,Z472⟩,Z1740,Z3335,(R (R (R Z5474 u43 43) u91 91) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z7439 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1902,Z3795,(R (R Z5855 u50 50) u60 60)⟩,⟨⟨(R u84 Z1001 84),(R Z7665 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2336,(R (R (R Z4615 u43 43) u60 60) u107 107),Z6803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6812,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1010 84),(R (R Z7695 u28 28) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2401,(R (R Z4741 u42 42) u76 76)⟩,⟨⟨Z268,Z6923,Z268,Z268⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7846 u104 104) u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u118 (R Z2821 u117 117) 118),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨Z485,(R (R Z7135 u28 28) u116 116),Z485,Z485⟩,Z1750,Z3372,(R (R (R Z5504 u60 60) u91 91) u117 117)⟩,⟨⟨(R u71 Z740 71),(R Z7446 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1923 u117 117),Z3809,(R (R Z5869 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6841 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z7741 u28 28),Z1079,Z1079⟩,Z2454,(R Z4833 u76 76)⟩,⟨⟨(R u71 Z321 71),(R Z6982 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1490 93),(R Z2875 u117 117),(R Z5290 u60 60)⟩,⟨⟨Z550,Z7199,Z550,Z550⟩,(R Z1791 u43 43),Z3447,(R Z5645 u60 60)⟩,⟨⟨Z798,(R Z7474 u104 104),Z798,Z798⟩,(R u7 Z1995 7),Z3886,Z6717⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6861 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R Z7768 u28 28) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2610 u116 116) u122 122),(R Z4884 u76 76)⟩,⟨⟨(R u7 Z338 7),Z7041,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1604 u91 91),(R u121 Z2963 121),(R Z5370 u26 26)⟩,⟨⟨(R u93 Z635 93),(R Z7270 u116 116),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1826,Z3546,(R (R (R Z5719 u43 43) u50 50) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z7541 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2119 121),(R Z4264 u26 26),Z6751⟩⟩,⟨⟨⟨Z163,Z6886,Z163,Z163⟩,⟨(R Z1203 u20 20),(R Z7818 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2661 u116 116),Z4986⟩,⟨⟨(R u1 Z398 1),Z7073,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1692 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5395 u26 26) u60 60)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z7390 u104 104) u116 116),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1859,Z3739,(R (R Z5801 u43 43) u107 107)⟩,⟨⟨Z915,Z7622,Z915,Z915⟩,Z2282,Z4472,(R Z6774 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7710 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2429,(R (R Z4749 u60 60) u76 76)⟩,⟨⟨Z288,(R Z6930 u116 116),Z288,Z288⟩,(R (R Z1336 u94 94) u122 122),Z2830,(R (R Z5198 u26 26) u42 42)⟩,⟨⟨(R Z489 u76 76),(R Z7153 u104 104),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1754,Z3378,(R Z5606 u60 60)⟩,⟨⟨(R u71 Z748 71),(R Z7452 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1931,Z3829,(R u58 Z6041 58)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6846 u28 28) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1106 118),(R (R Z7746 u28 28) u116 116),(R u118 Z1106 118),(R u118 Z1106 118)⟩,Z2487,(R (R Z4843 u50 50) u76 76)⟩,⟨⟨(R u71 Z326 71),(R Z6995 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2884,(R Z5312 u60 60)⟩,⟨⟨Z557,Z7224,Z557,Z557⟩,Z1803,Z3473,(R (R (R Z5678 u43 43) u60 60) u107 107)⟩,⟨⟨(R Z805 u76 76),(R (R Z7481 u104 104) u116 116),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u71 Z2018 71),(R Z4000 u76 76),Z6723⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R Z7780 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2623,(R (R Z4896 u60 60) u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z7051 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3055 121),(R (R Z5377 u26 26) u42 42)⟩,⟨⟨Z652,(R Z7278 u104 104),Z652,Z652⟩,Z1830,Z3613,(R (R (R (R Z5755 u42 42) u43 43) u50 50) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z7550 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2164,(R (R (R Z4279 u26 26) u43 43) u107 107),Z6756⟩⟩,⟨⟨⟨(R Z189 u76 76),Z6894,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1215 84),(R Z7824 u104 104),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2672,Z5005⟩,⟨⟨(R u65 Z422 65),(R Z7077 u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1700 65),(R (R Z3259 u125 125) u128 128),(R (R Z5405 u26 26) u50 50)⟩,⟨⟨(R u7 Z707 7),Z7416,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1869 u104 104) u116 116),Z3761,(R (R (R Z5806 u43 43) u50 50) u107 107)⟩,⟨⟨(R Z942 u20 20),Z7627,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R Z2292 u76 76) u107 107),(R (R (R Z4554 u42 42) u43 43) u107 107),Z6786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6827 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u29 29),(R (R Z7725 u104 104) u116 116),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2437,(R Z4777 u76 76)⟩,⟨⟨Z297,Z6939,Z297,Z297⟩,Z1358,Z2858,Z5240⟩,⟨⟨Z514,(R Z7170 u116 116),Z514,Z514⟩,Z1759,Z3386,(R (R (R Z5623 u43 43) u60 60) u107 107)⟩,⟨⟨Z770,Z7465,Z770,Z770⟩,(R u118 Z1969 118),Z3866,(R (R u58 Z6653 58) u104 104)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6851 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),(R (R Z7752 u28 28) u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z4856 u76 76)⟩,⟨⟨(R u71 Z330 71),(R Z7011 u104 104),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1578,(R (R Z2900 u54 54) u64 64),(R (R (R Z5343 u26 26) u43 43) u107 107)⟩,⟨⟨(R Z569 u28 28),(R Z7250 u28 28),(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1817 u107 107),Z3500,Z5701⟩,⟨⟨(R Z810 u76 76),(R Z7486 u116 116),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u71 Z2023 71),(R (R (R Z4016 u43 43) u76 76) u107 107),Z6732⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6872 u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7801 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2651,Z4926⟩,⟨⟨(R u71 Z362 71),Z7060,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1654 u94 94) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z5382 u26 26) u43 43) u107 107)⟩,⟨⟨Z663,Z7298,Z663,Z663⟩,Z1834,Z3619,(R (R Z5781 u42 42) u60 60)⟩,⟨⟨(R u84 Z894 84),(R Z7590 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z2183 u110 110) u122 122),(R (R Z4308 u26 26) u60 60),Z6761⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6903,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1226 84),(R Z7828 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z5036 u50 50)⟩,⟨⟨(R u65 Z431 65),Z7084,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1706,Z3319,(R (R Z5452 u60 60) u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z7421 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1885,Z3787,(R (R Z5815 u43 43) u107 107)⟩,⟨⟨(R u84 Z997 84),(R Z7641 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z4600 u43 43) u50 50) u107 107),(R Z6791 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6834 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1060 93),(R Z7734 u28 28),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R Z2449 u107 107),(R (R (R (R Z4790 u26 26) u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z317 7),(R Z6949 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u84 Z1438 84),Z2869,(R Z5266 u60 60)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z7195,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1763,Z3427,(R Z5636 u60 60)⟩,⟨⟨Z780,Z7470,Z780,Z780⟩,(R u7 Z1986 7),Z3881,Z6713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R (R Z7760 u28 28) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2547 121),(R (R (R (R Z4870 u43 43) u50 50) u76 76) u107 107)⟩,⟨⟨Z334,(R Z7020 u116 116),Z334,Z334⟩,Z1588,(R u121 Z2956 121),(R (R Z5357 u26 26) u50 50)⟩,⟨⟨(R Z625 u29 29),(R (R Z7255 u28 28) u116 116),(R Z625 u29 29),(R Z625 u29 29)⟩,Z1822,Z3521,(R Z5707 u60 60)⟩,⟨⟨(R u65 Z840 65),Z7519,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2047,Z4204,Z6741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z7809 u104 104),Z1182,Z1182⟩,Z2657,Z4934⟩,⟨⟨(R u71 Z368 71),(R Z7066 u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1659,Z3211,(R (R (R (R Z5386 u26 26) u43 43) u107 107) u117 117)⟩,⟨⟨Z683,(R Z7305 u116 116),Z683,Z683⟩,Z1838,Z3645,(R (R (R Z5790 u43 43) u50 50) u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z7610 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2242,Z4422,Z6767⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6909,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z7835 u104 104) u116 116),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u126 (R u118 Z2813 118) 126),(R Z5042 u50 50)⟩,⟨⟨Z473,(R Z7129 u28 28),Z473,Z473⟩,Z1741,Z3337,(R (R Z5494 u50 50) u91 91)⟩,⟨⟨(R u7 Z725 7),(R Z7442 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1919,Z3800,(R (R Z5860 u50 50) u60 60)⟩,⟨⟨(R u84 Z1002 84),(R Z7676 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2342 u110 110) u125 125),(R (R (R Z4616 u43 43) u60 60) u107 107),(R Z6804 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6813 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1013 84),(R Z7696 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2404,(R (R (R Z4742 u43 43) u76 76) u107 107)⟩,⟨⟨Z269,Z6924,Z269,Z269⟩,⟨Z1317,(R Z7847 u104 104),Z1317,Z1317⟩,Z2825,(R Z5056 u60 60)⟩,⟨⟨Z486,Z7146,Z486,Z486⟩,Z1751,Z3373,(R (R Z5508 u60 60) u91 91)⟩,⟨⟨(R u71 Z742 71),(R (R Z7448 u28 28) u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1924,Z3823,(R (R Z5871 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6843 u28 28) u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z7742 u28 28),Z1082,Z1082⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4836 u60 60) u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z6990 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2876,(R (R Z5301 u50 50) u60 60)⟩,⟨⟨Z551,(R Z7200 u116 116),Z551,Z551⟩,Z1792,Z3452,(R Z5661 u60 60)⟩,⟨⟨Z799,(R Z7477 u116 116),Z799,Z799⟩,(R u7 Z1996 7),(R Z3976 u76 76),Z6718⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z7771 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2613,(R Z4886 u76 76)⟩,⟨⟨(R u7 Z339 7),(R Z7043 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1606,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R u93 Z641 93),(R Z7273 u104 104),(R u93 Z641 93),(R u93 Z641 93)⟩,Z1827,Z3548,(R (R Z5724 u43 43) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z7544 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2126 121),(R (R Z4274 u26 26) u42 42),Z6752⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6889,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1205 u20 20),Z7820,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2662 u116 116),(R Z4989 u60 60)⟩,⟨⟨(R u65 Z415 65),Z7074,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1694 65),Z3256,(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7404,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z1865 u104 104) u116 116),Z3754,(R (R (R (R Z5803 u43 43) u50 50) u107 107) u117 117)⟩,⟨⟨Z932,(R Z7624 u104 104),Z932,Z932⟩,Z2285,(R (R Z4478 u43 43) u107 107),(R Z6777 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z7713 u104 104),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2430,(R Z4771 u76 76)⟩,⟨⟨Z294,Z6934,Z294,Z294⟩,(R (R Z1337 u94 94) u122 122),Z2836,(R (R (R Z5199 u26 26) u43 43) u107 107)⟩,⟨⟨(R Z490 u76 76),(R Z7156 u116 116),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1755,Z3382,(R (R (R Z5608 u42 42) u43 43) u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z7456 u104 104),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1937,Z3830,(R (R u58 Z6329 58) u104 104)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6847 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1112 118),(R Z7747 u28 28),(R u118 Z1112 118),(R u118 Z1112 118)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z4846 u76 76)⟩,⟨⟨(R u71 Z327 71),(R (R Z6996 u28 28) u104 104),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1553,Z2885,(R (R (R Z5317 u26 26) u42 42) u91 91)⟩,⟨⟨Z559,Z7227,Z559,Z559⟩,(R Z1813 u107 107),Z3489,(R Z5685 u60 60)⟩,⟨⟨(R Z806 u76 76),(R Z7482 u104 104),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u71 Z2019 71),(R Z4002 u76 76),Z6724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6867 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R (R Z7789 u104 104) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2632,(R (R (R Z4899 u60 60) u76 76) u117 117)⟩,⟨⟨(R u7 Z343 7),Z7053,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3069 u91 91) u107 107),(R (R Z5379 u26 26) u42 42)⟩,⟨⟨Z653,(R (R Z7285 u104 104) u116 116),Z653,Z653⟩,Z1831,Z3615,(R (R (R (R Z5759 u42 42) u43 43) u60 60) u107 107)⟩,⟨⟨Z859,Z7554,Z859,Z859⟩,Z2166,(R (R (R Z4280 u26 26) u43 43) u107 107),Z6757⟩⟩,⟨⟨⟨Z194,Z6895,Z194,Z194⟩,⟨Z1217,(R (R Z7825 u104 104) u116 116),Z1217,Z1217⟩,(R (R (R Z2688 u20 20) u50 50) u60 60),Z5009⟩,⟨⟨(R u65 Z424 65),Z7079,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1701 65),(R (R Z3260 u125 125) u128 128),(R (R (R Z5413 u26 26) u60 60) u117 117)⟩,⟨⟨(R u7 Z710 7),Z7417,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1870 u104 104) u116 116),Z3762,(R (R Z5808 u43 43) u107 107)⟩,⟨⟨(R u84 Z947 84),(R Z7630 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R Z2293 u76 76) u107 107),(R (R Z4582 u42 42) u60 60),(R Z6788 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,(R Z7730 u116 116),Z1046,Z1046⟩,Z2441,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z298,Z6940,Z298,Z298⟩,(R u84 Z1431 84),Z2859,(R Z5245 u60 60)⟩,⟨⟨(R Z519 u43 43),Z7173,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1760,Z3388,(R Z5626 u50 50)⟩,⟨⟨Z771,(R Z7466 u116 116),Z771,Z771⟩,(R (R Z1972 u104 104) u110 110),Z3868,(R u58 Z6661 58)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6853,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z7753 u28 28),Z1129,Z1129⟩,(R u121 Z2535 121),(R (R Z4857 u60 60) u76 76)⟩,⟨⟨(R u71 Z331 71),(R Z7014 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u93 Z1581 93),(R u118 Z2908 118),(R Z5349 u26 26)⟩,⟨⟨Z599,(R (R Z7252 u28 28) u104 104),Z599,Z599⟩,Z1818,Z3501,(R (R Z5703 u60 60) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z7502 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2041,(R Z4030 u76 76),Z6733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6874 u104 104),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z7803 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2652,Z4930⟩,⟨⟨(R u71 Z363 71),Z7061,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1655 u94 94) u128 128),(R (R Z3120 u122 122) u128 128),(R (R (R Z5383 u26 26) u43 43) u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7299,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1835,Z3620,(R (R (R Z5784 u42 42) u60 60) u117 117)⟩,⟨⟨Z899,(R Z7594 u28 28),Z899,Z899⟩,(R (R Z2185 u110 110) u122 122),(R Z4318 u91 91),(R Z6762 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6905,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1227 84),(R Z7830 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),Z5037⟩,⟨⟨Z436,Z7104,Z436,Z436⟩,Z1712,Z3325,(R (R Z5454 u42 42) u91 91)⟩,⟨⟨(R u7 Z720 7),Z7427,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1898,Z3793,(R (R Z5841 u50 50) u60 60)⟩,⟨⟨(R u84 Z998 84),(R (R Z7647 u28 28) u104 104),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R Z4602 u43 43) u107 107),Z6794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6837 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R (R Z7736 u28 28) u104 104),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2450 u107 107),(R (R (R Z4811 u60 60) u76 76) u91 91)⟩,⟨⟨(R u71 Z318 71),(R Z6957 u116 116),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1443 u76 76) u91 91),(R Z2872 u117 117),(R (R Z5275 u42 42) u60 60)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z7196,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,Z1764,Z3434,(R Z5638 u50 50)⟩,⟨⟨Z782,Z7471,Z782,Z782⟩,(R u7 Z1990 7),Z3882,Z6714⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6858 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2548 121),(R (R (R (R Z4874 u43 43) u60 60) u76 76) u107 107)⟩,⟨⟨(R u7 Z335 7),(R (R Z7029 u104 104) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1589,(R u121 Z2957 121),(R Z5360 u26 26)⟩,⟨⟨(R u93 Z628 93),(R Z7256 u28 28),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1823,Z3522,(R (R Z5715 u42 42) u60 60)⟩,⟨⟨(R u65 Z843 65),(R Z7520 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2052,(R (R Z4220 u43 43) u107 107),(R Z6743 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6879 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1184,(R (R Z7810 u104 104) u116 116),Z1184,Z1184⟩,Z2658,(R (R Z4964 u60 60) u91 91)⟩,⟨⟨(R Z386 u104 104),Z7069,(R Z386 u104 104),(R Z386 u104 104)⟩,(R u1 Z1663 1),Z3231,(R (R (R Z5387 u26 26) u43 43) u107 107)⟩,⟨⟨Z689,(R (R Z7357 u28 28) u104 104),Z689,Z689⟩,Z1846,Z3672,(R (R (R Z5796 u43 43) u50 50) u107 107)⟩,⟨⟨(R u84 Z905 84),Z7612,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2260,(R (R Z4434 u43 43) u107 107),Z6768⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6911,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1270 121),(R Z7840 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 (R u118 Z2815 118) 126),(R Z5044 u50 50)⟩,⟨⟨Z476,(R Z7130 u28 28),Z476,Z476⟩,Z1743,Z3351,(R (R (R Z5495 u50 50) u91 91) u117 117)⟩,⟨⟨(R u71 Z733 71),Z7443,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1920 u117 117),Z3803,(R (R Z5864 u60 60) u117 117)⟩,⟨⟨(R u84 Z1004 84),(R (R Z7680 u104 104) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2344 u110 110) u125 125),(R Z4696 u117 117),Z6806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6815,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7705,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R Z2423 u43 43),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨Z270,Z6925,Z270,Z270⟩,⟨Z1322,(R (R Z7848 u104 104) u116 116),Z1322,Z1322⟩,Z2826,(R Z5196 u26 26)⟩,⟨⟨(R Z487 u76 76),(R Z7147 u104 104),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1752,Z3375,(R Z5596 u60 60)⟩,⟨⟨(R u71 Z745 71),(R Z7449 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1925,Z3826,(R Z5872 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6844 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z7743 u28 28) u104 104),Z1088,Z1088⟩,(R (R Z2477 u46 46) u64 64),(R Z4838 u76 76)⟩,⟨⟨(R u71 Z324 71),(R Z6993 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2877 u117 117),(R Z5305 u60 60)⟩,⟨⟨Z553,Z7203,Z553,Z553⟩,Z1794,Z3471,(R (R (R Z5674 u43 43) u50 50) u107 107)⟩,⟨⟨Z800,(R Z7479 u104 104),Z800,Z800⟩,(R u7 Z1997 7),(R (R Z3986 u26 26) u76 76),Z6719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6864 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z7774 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2619,(R (R Z4887 u60 60) u76 76)⟩,⟨⟨(R u7 Z340 7),(R Z7048 u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1614,(R u121 Z3045 121),(R (R (R (R Z5373 u26 26) u42 42) u43 43) u107 107)⟩,⟨⟨(R u93 Z644 93),Z7275,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1828,Z3609,Z5751⟩,⟨⟨(R u65 Z853 65),(R Z7547 u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2128 121),(R (R Z4276 u26 26) u42 42),Z6753⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6892,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1209 84),Z7822,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2663 u116 116),Z4995⟩,⟨⟨(R u65 Z418 65),Z7075,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1695 65),Z3257,(R (R Z5403 u26 26) u50 50)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z7406 u104 104),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z1867 u104 104) u116 116),Z3756,(R (R (R Z5804 u43 43) u50 50) u107 107)⟩,⟨⟨(R Z938 u20 20),(R (R Z7625 u104 104) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2290 u76 76) u107 107),Z4484,(R Z6783 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z7715,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2431,(R Z4773 u76 76)⟩,⟨⟨Z295,Z6937,Z295,Z295⟩,(R (R Z1339 u94 94) u122 122),Z2856,(R Z5205 u26 26)⟩,⟨⟨(R Z492 u76 76),(R Z7158 u104 104),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1756,Z3384,(R (R Z5615 u42 42) u60 60)⟩,⟨⟨(R u71 Z751 71),Z7461,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1945 u46 46) u54 54),Z3854,(R (R u58 Z6341 58) u116 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z7749 u28 28) u104 104),Z1114,Z1114⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z4847 u60 60) u76 76)⟩,⟨⟨(R u71 Z328 71),(R (R Z6999 u28 28) u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1560,Z2897,(R (R (R (R Z5318 u26 26) u43 43) u91 91) u107 107)⟩,⟨⟨Z561,(R Z7248 u28 28),Z561,Z561⟩,(R Z1815 u107 107),Z3491,(R (R Z5696 u50 50) u60 60)⟩,⟨⟨(R Z807 u76 76),Z7483,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u71 Z2021 71),(R Z4004 u76 76),Z6725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R Z7794 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2634 u49 49) u59 59),(R (R Z4903 u60 60) u76 76)⟩,⟨⟨(R u7 Z344 7),Z7056,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1638,Z3107,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨Z654,(R Z7290 u116 116),Z654,Z654⟩,Z1832,Z3617,(R (R Z5766 u42 42) u60 60)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z7559 u104 104) u116 116),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z2171,(R Z4286 u26 26),(R Z6759 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6896 u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1219 84),(R Z7826 u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u65 Z427 65),(R Z7080 u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1703 65),(R (R Z3261 u125 125) u128 128),(R (R Z5415 u26 26) u60 60)⟩,⟨⟨(R u7 Z713 7),(R Z7418 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,Z3763,(R (R (R Z5809 u43 43) u60 60) u107 107)⟩,⟨⟨(R u84 Z950 84),Z7631,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2295,(R (R Z4594 u43 43) u107 107),Z6789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1051 93),Z7731,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2443,(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R u7 Z306 7),(R Z6941 u104 104),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1433,Z2860,(R Z5256 u60 60)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z7179,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1761,Z3422,(R Z5632 u50 50)⟩,⟨⟨Z774,Z7468,Z774,Z774⟩,(R u7 Z1981 7),Z3875,(R (R u58 Z6677 58) u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6854 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R (R Z7754 u28 28) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2541 121),(R (R (R Z4866 u42 42) u60 60) u76 76)⟩,⟨⟨(R u71 Z332 71),(R Z7017 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u93 Z1582 93),(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z5352 u26 26)⟩,⟨⟨(R Z620 u29 29),(R Z7253 u28 28),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1819,Z3503,(R Z5704 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z7510 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2042,(R Z4048 u76 76),(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6875 u104 104),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R Z7806 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2655,Z4932⟩,⟨⟨(R u71 Z365 71),Z7062,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1657 u128 128),(R (R Z3121 u116 116) u122 122),(R (R (R (R Z5384 u26 26) u43 43) u50 50) u107 107)⟩,⟨⟨Z679,Z7300,Z679,Z679⟩,Z1836,Z3642,(R (R Z5786 u42 42) u60 60)⟩,⟨⟨(R u84 Z901 84),(R Z7596 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z2187 u110 110) u122 122),(R (R (R Z4334 u43 43) u91 91) u107 107),Z6764⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6906,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1228,Z7831,Z1228,Z1228⟩,(R u126 (R u118 Z2809 118) 126),Z5039⟩,⟨⟨Z440,Z7107,Z440,Z440⟩,Z1739,Z3326,(R (R (R Z5471 u42 42) u60 60) u91 91)⟩,⟨⟨(R u7 Z722 7),Z7437,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1899,Z3794,(R Z5852 u60 60)⟩,⟨⟨(R u84 Z999 84),Z7659,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z4614 u43 43) u60 60) u107 107),Z6795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6839 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z7738 u28 28),Z1076,Z1076⟩,(R Z2452 u107 107),(R (R (R Z4829 u43 43) u76 76) u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z6972 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1485 93),(R Z2873 u117 117),(R (R (R Z5281 u43 43) u107 107) u117 117)⟩,⟨⟨Z547,(R Z7197 u104 104),Z547,Z547⟩,(R Z1787 u43 43),Z3443,(R (R Z5639 u50 50) u117 117)⟩,⟨⟨Z787,(R Z7472 u116 116),Z787,Z787⟩,(R u7 Z1992 7),Z3884,Z6715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R Z7762 u28 28) u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2556 u117 117),(R (R (R Z4875 u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z336 7),(R Z7034 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u93 Z1594 93),(R u121 Z2961 121),(R (R Z5363 u26 26) u42 42)⟩,⟨⟨(R u93 Z631 93),Z7266,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1824,Z3524,(R Z5716 u42 42)⟩,⟨⟨(R u65 Z845 65),(R (R Z7526 u28 28) u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2115 121),Z4236,Z6745⟩⟩,⟨⟨⟨Z141,(R Z6881 u116 116),Z141,Z141⟩,⟨Z1186,(R Z7813 u116 116),Z1186,Z1186⟩,Z2659,(R (R Z4982 u43 43) u107 107)⟩,⟨⟨Z387,Z7070,Z387,Z387⟩,(R u1 Z1672 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R (R Z5388 u26 26) u43 43) u60 60) u107 107)⟩,⟨⟨(R Z700 u110 110),(R Z7372 u104 104),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1848,Z3691,(R (R Z5799 u43 43) u107 107)⟩,⟨⟨(R u84 Z906 84),(R Z7613 u104 104),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2279,(R (R Z4436 u43 43) u107 107),Z6771⟩⟩,⟨⟨⟨Z247,(R Z6912 u104 104),Z247,Z247⟩,⟨(R u121 Z1271 121),(R Z7843 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 (R u118 Z2816 118) 126),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z483,(R (R Z7132 u28 28) u104 104),Z483,Z483⟩,Z1746,Z3353,(R (R (R Z5497 u50 50) u60 60) u91 91)⟩,⟨⟨(R u71 Z736 71),(R Z7444 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1921 u117 117),Z3805,(R Z5866 u60 60)⟩,⟨⟨(R u84 Z1007 84),(R Z7685 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2345 u110 110) u125 125),(R Z4704 u60 60),Z6807⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16200 ok16200)
