import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s24227 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144034160575987723) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 1117012562409111636) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989769924) (lf 114361558532116) (lf 990906280989769924) (lf 990906280989769924)) (lf 3244303)) (node (node (lf 1155085) (lf 981886979388424220) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 972858892499451912) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 972865490777276442) (lf 122610245001371) (lf 122610245001371)) (lf 3473729)) (node (node (lf 46731190509587) (lf 136347495350324) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909018) (lf 7305766411889671651336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15637995687) (lf 118759605190694) (lf 15637995687) (lf 15637995687)) (lf 3441021)) (node (node (lf 18143888236565) (lf 123151745450038) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 7453232280287582666764) (lf 4765294659) (lf 4765294659)) (node (lf 2089207) (lf 1044949475913433156) (lf 2089207) (lf 2089207)) (lf 112155286732811))) (node (node (node (lf 1597587) (lf 83568521281560) (lf 1597587) (lf 1597587)) (node (lf 3288653861) (lf 114358605488140) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 8560289130689348747284) (lf 14966972619) (lf 14966972619)) (lf 3244315)) (node (node (lf 647215) (lf 981896874993221660) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 828747002958528520) (lf 16040452263) (lf 16040452263)) (node (lf 69825364418591) (lf 8560027928508030550048) (lf 69825364418591) (lf 69825364418591)) (lf 3342667)) (node (node (lf 47832447000599) (lf 112155286896692) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 1044949471886901256) (lf 35738356244535) (lf 35738356244535)) (node (lf 1654954) (lf 1044936280029069354) (lf 1654954) (lf 1654954)) (lf 9060401163)) (node (node (lf 6375596059) (lf 981886979388538938) (lf 6375596059) (lf 6375596059)) (node (lf 11953832472922519257092) (lf 972886380558991372) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2105565) (lf 9060401206))) (node (node (node (lf 11074117765) (lf 1116976278525362200) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 13960151157) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 936838892513165334) (lf 6107619411) (lf 6107619411)) (lf 3309863)) (node (node (lf 1187857) (lf 1144008871808237612) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8560009900915381501960) (lf 106114751766673) (lf 106114751766673)) (node (lf 23623114846) (lf 7305766425083811184672) (lf 23623114846) (lf 23623114846)) (lf 3539291)) (node (node (lf 101715631349911) (lf 136347495612468) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551866543) (lf 936830095748923404) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449976881) (lf 999917876343980080) (lf 7449976881) (lf 7449976881)) (lf 3624108043)) (node (node (lf 35736342732825) (lf 105558754000960) (lf 35736342732825) (lf 35736342732825)) (node (lf 1477237857281687560) (lf 7453178241490100633620) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 1153061708850118846) (lf 105562445086784))) (node (node (node (lf 4899151881) (lf 5637570588) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292621) (lf 7231754255613330292744) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354476007576) (lf 936856484699471894) (lf 136354476007576) (lf 136354476007576)) (lf 3359031)) (node (node (lf 14027202705) (lf 9150503889449974857772) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 936842190108573704) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 141302345375905) (lf 855785095276511268) (lf 141302345375905) (lf 141302345375905)) (lf 3457393)) (node (node (lf 7969822190145161576596) (lf 105558753935414) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691389089) (lf 6051252709085342334988) (lf 106115691389089) (lf 106115691389089)) (node (lf 2023635) (lf 114362766786634) (lf 2023635) (lf 2023635)) (lf 136348770959388)) (node (node (lf 123708011454609) (lf 136347495596104) (lf 123708011454609) (lf 123708011454609)) (node (lf 59928551710733) (lf 972867689397911572) (lf 59928551710733) (lf 59928551710733)) (lf 3482023) (lf 981896874993221643)))) (node (node (node (node (lf 548899) (lf 83566373601304) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 1144050653250650196) (lf 29140078338083) (lf 29140078338083)) (node (lf 1695823) (lf 936856484565254164) (lf 1695823) (lf 1695823)) (lf 3178773)) (node (node (lf 81000833945388945089052676) (lf 105557948629020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 5903633718300100444168) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253801626) (lf 7305658335394219212826) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195205)) (node (node (lf 46732801155093) (lf 981886979388424244) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 8191210127429340741640) (lf 105016045559963) (lf 105016045559963)) (node (lf 135255501095078) (lf 972881984257245222) (lf 135255501095078) (lf 135255501095078)) (lf 3359103)) (node (node (lf 10477894764999764770828) (lf 136347495612470) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6644359235) (lf 936842190377009164) (lf 6644359235) (lf 6644359235)) (node (lf 206716307161204) (lf 1044953874094161990) (lf 206716307161204) (lf 206716307161204)) (lf 5771788299))) (node (node (node (lf 872488965) (lf 1116976278525083672) (lf 872488965) (lf 872488965)) (node (lf 7046750217) (lf 114359276625942) (lf 7046750217) (lf 7046750217)) (node (lf 16040845519) (lf 936833394954944534) (lf 16040845519) (lf 16040845519)) (lf 3375389)) (node (node (lf 1302673) (lf 136347495596060) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 6051252706886319079432) (lf 35737416622125) (lf 35737416622125)) (node (lf 123710025195727) (lf 7305658338692754096160) (lf 123710025195727) (lf 123710025195727)) (lf 3375445)) (node (node (lf 84023517546408279781031942) (lf 136347495497780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956063) (lf 5534689831825006821388) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315497005) (lf 891813893100847152) (lf 7315497005) (lf 7315497005)) (lf 774702701744422923)) (node (node (lf 10805829787) (lf 918836584202731578) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 6124994653782087483412) (lf 1630279) (lf 1630279)) (lf 2089087) (lf 136348502523958))) (node (node (node (lf 13221798021) (lf 9372062965723380514840) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 114362766237770) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531287650685304900) (lf 972868789043773462) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3309867)) (node (node (lf 2214731785) (lf 981879282806997036) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 8560027915313891016712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025212121) (lf 936857584882204704) (lf 123710025212121) (lf 123710025212121)) (lf 3342687)) (node (node (lf 119309428007063) (lf 1144034160575987764) (lf 119309428007063) (lf 119309428007063)) (node (lf 1144019871287689374) (lf 8781316788803793485836) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 202317522370608) (lf 114361961480254) (lf 202317522370608) (lf 202317522370608)) (lf 4832067595)) (node (node (lf 53330676293657) (lf 9150503900445091135552) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 6051252713483388846100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249067233) (lf 981890277923356683))) (node (node (node (lf 79174032212100) (lf 139646432870428) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511141) (lf 8190984947447971807240) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794139) (lf 936859783234404374) (lf 1794139) (lf 1794139)) (lf 3359035)) (node (node (lf 1812127763) (lf 1116987273641623596) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 7231916385199915925512) (lf 34638307581975) (lf 34638307581975)) (node (lf 9445746396616225063072) (lf 936857585150640164) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375481)) (node (node (lf 50031738724379) (lf 112155286896694) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171361) (lf 7231844329804901122060) (lf 106115557171361) (lf 106115557171361)) (node (lf 991349) (lf 127557308973160) (lf 991349) (lf 991349)) (lf 837764092583575563)) (node (node (lf 1008911880453079184) (lf 1117012562409111624) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12249124496039062568972) (lf 7231871355800711905300) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3178761) (lf 119852807913483)))) (node (node (node (node (lf 1335429) (lf 981868287690506264) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 9372063002007264231514) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 936857584076898324) (lf 6375989319) (lf 6375989319)) (lf 3211543)) (node (node (lf 112711552835717) (lf 1116998268757737500) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 828744803935240200) (lf 11879702699) (lf 11879702699)) (node (lf 14832853197) (lf 114361558581274) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 83417800140907063963435012) (lf 105557948629044) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 8191237149027105013768) (lf 102816351084699) (lf 102816351084699)) (node (lf 991337) (lf 936857585284857894) (lf 991337) (lf 991337)) (lf 3506559)) (node (node (lf 1279039888305586188) (lf 1144050653250650166) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 8560081960708442816524) (lf 13624729795) (lf 13624729795)) (lf 136904835801273) (lf 136347495333895))) (node (node (node (lf 2483134469) (lf 837753098406936600) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667527847972) (lf 101166210785318) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1008921229322190992) (lf 828750302432985110) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522845)) (node (node (lf 1695883) (lf 1144034160575987740) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 828750301493461000) (lf 4362477613) (lf 4362477613)) (node (lf 140202833862815) (lf 7231916398394055458848) (lf 140202833862815) (lf 140202833862815)) (lf 3490133)) (node (node (lf 86871553228934) (lf 1008918473160097844) (lf 86871553228934) (lf 86871553228934)) (node (lf 96111964126363120197550110) (lf 6124985642184786214924) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1648386740299874350) (lf 936856486444302384) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 83568521052171)) (node (node (lf 10671579287) (lf 1116994970223018042) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 7305586274501646270484) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 14093884496544902398014) (lf 918836583665713163))) (node (node (node (lf 319495) (lf 918828887084204060) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1071978764957499486) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641470535) (lf 882806692101259286) (lf 52232641470535) (lf 52232641470535)) (lf 3506477)) (node (node (lf 10805715085) (lf 864785692092792876) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 7231871349203642138632) (lf 3691421747) (lf 3691421747)) (node (lf 141302345490649) (lf 1044953871544025120) (lf 141302345490649) (lf 141302345490649)) (lf 3490145)) (node (node (lf 119307280490633) (lf 102259413696566) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 936831195260567564) (lf 1581121) (lf 1581121)) (node (lf 958515) (lf 114362364133444) (lf 958515) (lf 958515)) (lf 5637373963)) (node (node (lf 87046201075363972919787536) (lf 1144019866924777536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13893214411) (lf 7231844334202947633172) (lf 13893214411) (lf 13893214411)) (lf 17248821441) (lf 9060384840))) (node (node (node (lf 106507) (lf 119852807667740) (lf 106507) (lf 106507)) (node (lf 846773498580123812) (lf 5903624711100845686792) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12765696389844703002650) (lf 6051252716781923729434) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3506491)) (node (node (lf 14161191059) (lf 9150593961442522431532) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 972874285662470152) (lf 136902151184537) (lf 136902151184537)) (node (lf 15570862244) (lf 828759099599880230) (lf 15570862244) (lf 15570862244)) (lf 3473785)) (node (node (lf 120407194820755) (lf 136347495497782) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197630113) (lf 8191075021639542636556) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523817079) (lf 936856487383826494) (lf 8523817079) (lf 8523817079)) (lf 1008900880973791243)) (node (node (lf 2617548835) (lf 1008918473160163404) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 8191102047635353419796) (lf 114912724082829) (lf 114912724082829)) (lf 3178765) (lf 119852807929867)))) (node (node (node (node (lf 1597575) (lf 83566508015640) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 999873891919446024) (lf 3691372583) (lf 3691372583)) (node (lf 14027448519) (lf 8560199058696801173524) (lf 14027448519) (lf 14027448519)) (lf 3326231)) (node (node (lf 918828891447050372) (lf 136347495497756) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452199) (lf 936831194992132104) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034775) (lf 6125057710773940551712) (lf 53332690034775) (lf 53332690034775)) (lf 3162443)) (node (node (lf 10201768082) (lf 981890277923356724) (lf 10201768082) (lf 10201768082)) (node (lf 12953559227) (lf 936859782294880264) (lf 12953559227) (lf 12953559227)) (node (lf 16040681643) (lf 1044949473900167206) (lf 16040681643) (lf 16040681643)) (lf 9060122635)) (node (node (lf 4228128799) (lf 8265006138411358617658) (lf 4228128799) (lf 4228128799)) (node (lf 42336097181763) (lf 7305766414088694906892) (lf 42336097181763) (lf 42336097181763)) (lf 1007707) (lf 102258474139659))) (node (node (node (lf 10000343173) (lf 9150449835259330035736) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 114361021456432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159329734800) (lf 936836693489877014) (lf 123159329734800) (lf 123159329734800)) (lf 3277089)) (node (node (lf 1433759) (lf 918828887084269612) (lf 1433759) (lf 1433759)) (node (lf 532529) (lf 7453205256490795139080) (lf 532529) (lf 532529)) (node (lf 9371954918371161129118) (lf 891813892027105312) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359067)) (node (node (lf 18143619768329) (lf 136347495596084) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 7010429357724455305228) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114718415) (lf 972886382974910512) (lf 17114718415) (lf 17114718415)) (lf 1116976279800709144)) (node (node (lf 14966579351) (lf 9371927876426256826426) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 6493947549655459119124) (lf 40136939708425) (lf 40136939708425)) (lf 140204310388959) (lf 1116994970222805003))) (node (node (node (lf 1368199) (lf 1144008871808172060) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 5903588682303826657288) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104419007622332438) (lf 1044936278686892054) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3424565)) (node (node (lf 11879456905) (lf 94563771940908) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 972868788104249352) (lf 12550824099) (lf 12550824099)) (node (lf 123709890961617) (lf 828759099465662500) (lf 123709890961617) (lf 123709890961617)) (lf 3285391)) (node (node (lf 119309428072601) (lf 981886979388424246) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441187619047604256) (lf 7231817308207136849932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1007699) (lf 114362498351174) (lf 1007699) (lf 1007699)) (lf 123151744991243)) (node (node (lf 123708011454623) (lf 9372062987713613070400) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698504387) (lf 8560009907512451268628) (lf 14698504387) (lf 14698504387)) (lf 3260675) (lf 136348770959432))) (node (node (node (lf 1155211) (lf 102259413696540) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 7231790284410349322248) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610379350219) (lf 7231844337501482516506) (lf 122610379350219) (lf 122610379350219)) (lf 3350935)) (node (node (lf 12013756563) (lf 5637586996) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 118759604944904) (lf 136352328261784) (lf 136352328261784)) (node (lf 16040927431) (lf 882806693175001126) (lf 16040927431) (lf 16040927431)) (lf 3219847)) (node (node (lf 981871590588432522) (lf 1117004865827602486) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595480224) (lf 6494001588452941152268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523800631) (lf 972886384317087812) (lf 8523800631) (lf 8523800631)) (lf 102258474123275)) (node (node (lf 11208532131) (lf 9150593979034708475980) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 936845489448812564) (lf 121510062301381) (lf 121510062301381)) (lf 3293453) (lf 139647037456470))))) (node (node (node (node (node (lf 286731) (lf 1117015860944044043) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1144034160575987796) (lf 12013887651) (lf 12013887651)) (node (lf 990906280989769868) (lf 1044936278552674324) (lf 990906280989769868) (lf 990906280989769868)) (lf 3260687)) (node (node (lf 42333143965709) (lf 1008908577555300380) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485359) (lf 8191020976244990836744) (lf 7449485359) (lf 7449485359)) (node (lf 120410684874907) (lf 7305649328194964455450) (lf 120410684874907) (lf 120410684874907)) (lf 3506497)) (node (node (lf 46732801122323) (lf 139646432886836) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957843482) (lf 7453340364479616499720) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135255904026822) (lf 999900283486847014) (lf 135255904026822) (lf 135255904026822)) (lf 3473789)) (node (node (lf 18143888236557) (lf 136347495596086) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 936839991353720844) (lf 5033730115) (lf 5033730115)) (node (lf 2039929) (lf 118761216065606) (lf 2039929) (lf 2039929)) (lf 9060384820))) (node (node (node (lf 1597603) (lf 83568655499288) (lf 1597603) (lf 1597603)) (node (lf 2617548809) (lf 101165002874900) (lf 2617548809) (lf 2617548809)) (node (lf 16040714443) (lf 5903651740395191353366) (lf 16040714443) (lf 16040714443)) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 1117004865827602460) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 7453178234893030866952) (lf 16040583343) (lf 16040583343)) (node (lf 105784551419033653416149022) (lf 6494001599448057430048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391821)) (node (node (lf 84022336846697872777953286) (lf 5637734452) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 1071971069651173384) (lf 35738356244527) (lf 35738356244527)) (node (lf 15973564586) (lf 936857585553293354) (lf 15973564586) (lf 15973564586)) (lf 136348502523915)) (node (node (lf 4228112407) (lf 1008908577555415098) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 118761215590412) (lf 13758931139) (lf 13758931139)) (lf 2105533) (lf 5771804683))) (node (node (node (lf 13221601413) (lf 9150566928849641881624) (lf 13221601413) (lf 13221601413)) (node (lf 12550774955) (lf 13960151163) (lf 12550774955) (lf 12550774955)) (node (lf 14698569923) (lf 828753600967917590) (lf 14698569923) (lf 14698569923)) (lf 3457321)) (node (node (lf 1140957193) (lf 94562832269356) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 6493992579054663139336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556818464) (lf 7305793446681575456800) (lf 193520556818464) (lf 193520556818464)) (lf 3211615)) (node (node (lf 119307817394327) (lf 139646433148980) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551866527) (lf 972858892767887372) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449944113) (lf 1044953872617766960) (lf 7449944113) (lf 7449944113)) (lf 102258473926667)) (node (node (lf 53328528777241) (lf 1116998268757803072) (lf 53328528777241) (lf 53328528777241)) (node (lf 1477237857281671176) (lf 936833394820726804) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 1153061708849987774) (lf 105562176667712))) (node (node (node (lf 79791760533807327459983364) (lf 5771788316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 7453115184498247565320) (lf 103915460059301) (lf 103915460059301)) (node (lf 16644776088) (lf 972885281718435862) (lf 16644776088) (lf 16644776088)) (lf 3408183)) (node (node (lf 1204243) (lf 9371864818334892130348) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 972870987127537672) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9445746397716005191888) (lf 114361558663204) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 105558888153142) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197744825) (lf 6125039685380314759180) (lf 141300197744825) (lf 141300197744825)) (node (lf 2023603) (lf 1044946176573243466) (lf 2023603) (lf 2023603)) (lf 139646432673803)) (node (node (lf 864779649745617040) (lf 139646433132616) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1495254455082893380) (lf 8191093040436098662420) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 3514795) (lf 1008918473160097803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83566507819032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 1117012562409111638) (lf 3557138469) (lf 3557138469)) (node (lf 5302214727) (lf 972885281584218132) (lf 5302214727) (lf 5302214727)) (lf 3195157)) (node (node (lf 81000834017446539126980612) (lf 105558753935388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 6051207670890045292552) (lf 4228243495) (lf 4228243495)) (node (lf 990912328639266970) (lf 8560081968405024210970) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227973)) (node (node (lf 46731190509573) (lf 1008908577555300404) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399583387) (lf 7453367386077380771848) (lf 103916399583387) (lf 103916399583387)) (node (lf 135255903748262) (lf 936856485773213734) (lf 135255903748262) (lf 135255903748262)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 139646433148982) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 7231916387398939181068) (lf 13356277955) (lf 13356277955)) (node (lf 206716307144808) (lf 122060287901790) (lf 206716307144808) (lf 206716307144808)) (lf 119852807651339))) (node (node (node (lf 1409359877) (lf 1143997876691959832) (lf 1409359877) (lf 1409359877)) (node (lf 3288637449) (lf 114359545012250) (lf 3288637449) (lf 3288637449)) (node (lf 123709085573325) (lf 8191048005539336503318) (lf 123709085573325) (lf 123709085573325)) (lf 3391773)) (node (node (lf 1433745) (lf 139646433132572) (lf 1433745) (lf 1433745)) (node (lf 3288719405) (lf 6125039683181291503624) (lf 3288719405) (lf 3288719405)) (node (lf 140202833862875) (lf 936839992695898144) (lf 140202833862875) (lf 140202833862875)) (lf 3391829)) (node (node (lf 711652314142883974) (lf 139646433034292) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576148527) (lf 5682263784414951669772) (lf 34638576148527) (lf 34638576148527)) (node (lf 1957999) (lf 114361558761520) (lf 1957999) (lf 1957999)) (lf 83571943833624)) (node (node (lf 10805829783) (lf 9150503897146556252218) (lf 10805829783) (lf 10805829783)) (node (lf 47833655337027) (lf 6493929535256949604372) (lf 47833655337027) (lf 47833655337027)) (lf 69826438225983) (lf 139646432886795))) (node (node (node (lf 1105927) (lf 94561624227868) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 14497218683) (lf 1417261) (lf 1417261)) (node (lf 1531287650685304852) (lf 7231916392896497319958) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3375405)) (node (node (lf 3288473609) (lf 1116987273641377836) (lf 3288473609) (lf 3288473609)) (node (lf 105564995960976) (lf 6494001586253917896712) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025212113) (lf 8560181050895361425440) (lf 123710025212113) (lf 123710025212113)) (lf 3375457)) (node (node (lf 101715631349909) (lf 1117015860944044084) (lf 101715631349909) (lf 101715631349909)) (node (lf 9371810785588751483038) (lf 6124994649384040972300) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 202317522337840) (lf 118760007991358) (lf 202317522337840) (lf 202317522337840)) (lf 112159246352412)) (node (node (lf 87045020344130017658339344) (lf 981890277923520576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175202411205714526218) (lf 6125039689778361270292) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17249067201) (lf 1008911876090232843))) (node (node (node (lf 83572078723204) (lf 4832280604) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318390243469) (lf 8559919828922833928200) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909905995) (lf 118761215672342) (lf 52232909905995) (lf 52232909905995)) (lf 3391803)) (node (node (lf 10134659219) (lf 1144008871808499756) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 7305703361494888349704) (lf 65424633159703) (lf 65424633159703)) (node (lf 15637979301) (lf 118761215787044) (lf 15637979301) (lf 15637979301)) (lf 3408249)) (node (node (lf 85231410240267290920763402) (lf 5637734454) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557105825) (lf 7305631306099873546252) (lf 106115557105825) (lf 106115557105825)) (node (lf 958549) (lf 130855843856494) (lf 958549) (lf 958549)) (lf 864785690750451723)) (node (node (lf 8265006124671624741008) (lf 1144034160575987784) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1495254455082844172) (lf 7305658332095684329492) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 3211529) (lf 123154631229524)))) (node (node (node (node (lf 1597573) (lf 1116976278524887064) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 114358337101832) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 972886381095862292) (lf 7449731143) (lf 7449731143)) (lf 3227927)) (node (node (lf 774698310208405636) (lf 1144019866924613660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 7231799291609604079624) (lf 11879702695) (lf 11879702695)) (node (lf 15101305037) (lf 1044936278955327514) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 918839882200645684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 936857583271591944) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 860233) (lf 972886382303821862) (lf 860233) (lf 860233)) (lf 3539327)) (node (node (lf 1302559) (lf 864793387868880954) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 891813890684928012) (lf 14161600707) (lf 14161600707)) (lf 1153058410315186392) (lf 136347495333899))) (node (node (node (lf 4630618117) (lf 837753099212242968) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667527831560) (lf 101166210834470) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 114912791199888) (lf 7010483406417541988374) (lf 114912791199888) (lf 114912791199888)) (lf 3178785)) (node (node (lf 1302663) (lf 1117015860944044060) (lf 1302663) (lf 1302663)) (node (lf 401453) (lf 7010483398720960593928) (lf 401453) (lf 401453)) (node (lf 1144037465621479630) (lf 7305703374689027883040) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3539285)) (node (node (lf 1253401) (lf 1117004865827602484) (lf 1253401) (lf 1253401)) (node (lf 96114251527134608588390430) (lf 6272559594774731063308) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2089199) (lf 972885283463266352) (lf 2089199) (lf 2089199)) (lf 83571944112152)) (node (node (lf 12819095707) (lf 1144016568389894202) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 936831195797438484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 14093884496544365527102) (lf 102260219002891))) (node (node (node (lf 581639) (lf 94563637493788) (lf 581639) (lf 581639)) (node (lf 11068262641749675245580) (lf 5460866824533992112136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 891813891356016662) (lf 52232641372183) (lf 52232641372183)) (lf 3522861)) (node (node (lf 11879456909) (lf 864785692227010604) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 7305658325498614562824) (lf 3959857203) (lf 3959857203)) (node (lf 123710025179297) (lf 828753601907441700) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 119309428007061) (lf 918836583665713206) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356162593) (lf 6051225687487578062860) (lf 35738356162593) (lf 35738356162593)) (node (lf 1007735) (lf 118760410644548) (lf 1007735) (lf 1007735)) (lf 9060401180)) (node (node (lf 87046201075363972785569808) (lf 1144019866924793920) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 120410282221763) (lf 7305631310497920057364) (lf 120410282221763) (lf 120410282221763)) (lf 3162371) (lf 9060401224))) (node (node (node (lf 221195) (lf 123151745204252) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 6124985639985762959368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765696389844702937114) (lf 6125039693076896153626) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522875)) (node (node (lf 10403111059) (lf 9372062976718496792620) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 855785093397463048) (lf 16644571321) (lf 16644571321)) (node (lf 1605796) (lf 7305703377987562766374) (lf 1605796) (lf 1605796)) (lf 3506553)) (node (node (lf 120409073901723) (lf 139646433034294) (lf 120409073901723) (lf 120409073901723)) (node (lf 7121298999747529801888) (lf 6493992581253686394892) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121147479) (lf 8191237178713918963774) (lf 8121147479) (lf 8121147479)) (lf 1116987274648551468)) (node (node (lf 2886000675) (lf 1117004865827668044) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849541) (lf 8560036929110215540756) (lf 121509793849541) (lf 121509793849541)) (lf 3195149) (lf 123151745466379)))) (node (node (node (node (lf 1204363) (lf 864774695634239512) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 792710508083281932) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966989007) (lf 118761215655956) (lf 14966989007) (lf 14966989007)) (lf 3408153)) (node (node (lf 253969) (lf 139646433034268) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 972859992011096072) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701915) (lf 6493992592248802672672) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 83572884127876) (lf 1008911876090232884) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 972888579313844232) (lf 12685107373) (lf 12685107373)) (node (lf 1949898) (lf 999917875672891430) (lf 1949898) (lf 1949898)) (lf 9060139019)) (node (node (lf 6375612447) (lf 9150449853951027707962) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 8191210129628363997196) (lf 46734143692867) (lf 46734143692867)) (lf 1007675) (lf 105557411676171))) (node (node (node (lf 11074084997) (lf 83568521445400) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 1044931878425788464) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 8191075027137100775446) (lf 1728595) (lf 1728595)) (lf 3211559)) (node (node (lf 1695903) (lf 981879282806980652) (lf 1695903) (lf 1695903)) (node (lf 401425) (lf 936836692550352904) (lf 401425) (lf 401425)) (node (lf 1144037465621381278) (lf 114361558630432) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391835)) (node (node (lf 18143619751945) (lf 139646433132596) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117051) (lf 7231790286609372577804) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114718383) (lf 8560181059691454447664) (lf 17114718383) (lf 17114718383)) (lf 94560953008139)) (node (node (lf 14966841503) (lf 9150593969139103825978) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 828747003763834900) (lf 57729259986953) (lf 57729259986953)) (lf 140204310388927) (lf 1144016568389681163))) (node (node (node (lf 1630343) (lf 3624304668) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 6124949611188743929864) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 136904298930329) (lf 7305766419586253045782) (lf 136904298930329) (lf 136904298930329)) (lf 3473717)) (node (node (lf 14026940553) (lf 1116987273641525292) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 8560036922513145774088) (lf 12550824083) (lf 12550824083)) (node (lf 123709890896033) (lf 7231916400593078714404) (lf 123709890896033) (lf 123709890896033)) (lf 3309935)) (node (node (lf 119309428007049) (lf 1008908577555300406) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926222913568) (lf 7305604284502109274124) (lf 175926222913568) (lf 175926222913568)) (node (lf 1007667) (lf 118760544862278) (lf 1007667) (lf 1007667)) (lf 136347495137287)) (node (node (lf 106113677861009) (lf 1117004865827602504) (lf 106113677861009) (lf 106113677861009)) (node (lf 8043708269824413548682) (lf 6125057704176870785044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3318163) (lf 139647305891912))) (node (node (node (lf 1269899) (lf 918836583665713180) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 7305577260705321746440) (lf 1433647) (lf 1433647)) (node (lf 122610379350171) (lf 7305631313796454940698) (lf 122610379350171) (lf 122610379350171)) (lf 3375425)) (node (node (lf 14161240211) (lf 5771804724) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 999900281473581064) (lf 1531963) (lf 1531963)) (node (lf 16040927399) (lf 891813892429758502) (lf 16040927399) (lf 16040927399)) (lf 3375485)) (node (node (lf 981886983952621706) (lf 1144026463994478646) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9445602264933327044768) (lf 828753600296828940) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7986667575) (lf 936859786321412164) (lf 7986667575) (lf 7986667575)) (lf 105557411659787)) (node (node (lf 11476967587) (lf 9372062994310682837068) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 972874286467776532) (lf 114912724033677) (lf 114912724033677)) (lf 3326221) (lf 139646433148939))))) (node (node (node (node (node (lf 286739) (lf 1144037459110920203) (lf 286739) (lf 286739)) (node (lf 801734203301724323) (lf 1117015860944044116) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 990904631520952460) (lf 7305766418486741418004) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293455)) (node (node (lf 42334217805837) (lf 1116994970222805020) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 8559955857719852957704) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253867210) (lf 8560027925209495666714) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522881)) (node (node (lf 29139004497941) (lf 102259413696564) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104749883086422042) (lf 936853185225015304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135255904026790) (lf 1044936279760633894) (lf 135255904026790) (lf 135255904026790)) (lf 3506557)) (node (node (lf 15944730714125) (lf 139646433132598) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 8191102043237306908684) (lf 5033746499) (lf 5033746499)) (node (lf 1693419988264583272) (lf 999913479773864006) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 5637570571))) (node (node (node (lf 7158066364012550996100) (lf 981868287690702872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 114359142359060) (lf 3288653833) (lf 3288653833)) (node (lf 14966972615) (lf 7231817313704694988822) (lf 14966972615) (lf 14966972615)) (lf 3293467)) (node (node (lf 1187979) (lf 1144026463994478620) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 936833394015420424) (lf 1450033) (lf 1450033)) (node (lf 105785658228184424664121374) (lf 828753601639006240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457357)) (node (node (lf 84023517438318590189256710) (lf 5771952180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 999917873659625480) (lf 69823350956091) (lf 69823350956091)) (node (lf 893005) (lf 855785096081817648) (lf 893005) (lf 893005)) (lf 83571943637016)) (node (node (lf 6375596055) (lf 1116994970222919738) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 1044949472155336716) (lf 13758931077) (lf 13758931077)) (lf 1810621) (lf 119852807667723))) (node (node (node (lf 11074183301) (lf 9371927857734559154200) (lf 11074183301) (lf 11074183301)) (node (lf 12550791339) (lf 114361960931390) (lf 12550791339) (lf 12550791339)) (node (lf 14698569875) (lf 7231871356900223533078) (lf 14698569875) (lf 14698569875)) (lf 3195179)) (node (node (lf 2214731789) (lf 918828887084285996) (lf 2214731789) (lf 2214731789)) (node (lf 105564995961004) (lf 828752500516749320) (lf 105564995961004) (lf 105564995961004)) (node (lf 193520556818464) (lf 936856485370560544) (lf 193520556818464) (lf 193520556818464)) (lf 3277151)) (node (node (lf 101715094462601) (lf 1008926169741606964) (lf 101715094462601) (lf 101715094462601)) (node (lf 864796144299262110) (lf 8191020978444014092300) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 202317522370664) (lf 882809992917844030) (lf 202317522370664) (lf 202317522370664)) (lf 105557411463179)) (node (node (lf 53328528777233) (lf 1144019866924679232) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 972862191839690772) (lf 1663051) (lf 1663051)) (lf 1148553160883421374) (lf 105558888153099))) (node (node (node (lf 684626317392527492) (lf 123151745187868) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 936825697433911304) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354476007576) (lf 936857584211116054) (lf 136354476007576) (lf 136354476007576)) (lf 3424567)) (node (node (lf 1543675923) (lf 981879282807242796) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 828759097586614280) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9445746397716005191840) (lf 118759605174308) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359091)) (node (node (lf 7969822190145161560200) (lf 981890277923356726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691323553) (lf 6493974566855176880140) (lf 106115691323553) (lf 106115691323553)) (node (lf 1728691) (lf 14497218744) (lf 1728691) (lf 1728691)) (lf 94561490010123)) (node (node (lf 1008894837821472912) (lf 136347495612488) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1495237412451287052) (lf 6494001592850987663380) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3547567) (lf 9060401236)))) (node (node (node (node (lf 1106053) (lf 837753097467166744) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 1144034160575987798) (lf 11611185315) (lf 11611185315)) (node (lf 6375989323) (lf 8191237155624174780436) (lf 6375989323) (lf 6375989323)) (lf 3227925)) (node (node (lf 112709673787525) (lf 105558888153116) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 6124994647185017716744) (lf 7449468967) (lf 7449468967)) (node (lf 999919527894007962) (lf 882806692369694746) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 46732801187861) (lf 1116994970222805044) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 936856483759947784) (lf 105015911276699) (lf 105015911276699)) (node (lf 1908841) (lf 972885282792177702) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 1279039888305635340) (lf 1117012562409111606) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 7305703363693911605260) (lf 13624713411) (lf 13624713411)) (node (lf 136905775325369) (lf 127557846040680) (lf 136905775325369) (lf 136905775325369)) (lf 119856096297012))) (node (node (node (lf 4630585349) (lf 83568521297944) (lf 4630585349) (lf 4630585349)) (node (lf 7046733833) (lf 792721503602212896) (lf 7046733833) (lf 7046733833)) (node (lf 123709085556881) (lf 6125039690877872898070) (lf 123709085556881) (lf 123709085556881)) (lf 3440925)) (node (node (lf 1695889) (lf 136347495612444) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 6272613635771236352008) (lf 4362477615) (lf 4362477615)) (node (lf 123710025195679) (lf 8560036935707285307424) (lf 123710025195679) (lf 123710025195679)) (lf 3424597)) (node (node (lf 83573018345606) (lf 112155823800372) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216705591) (lf 5903624713299868942348) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523735119) (lf 118759605272624) (lf 8523735119) (lf 8523735119)) (lf 837753097467133963)) (node (node (lf 12819112095) (lf 981886979388637242) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 828744804740546580) (lf 47834058006599) (lf 47834058006599)) (lf 14093884496544902529118) (lf 864793387331960843))) (node (node (node (lf 73735) (lf 837764092583575580) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 122059750285406) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308434414017740820) (lf 936845489583030294) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391789)) (node (node (lf 3288604689) (lf 837764094328520748) (lf 3288604689) (lf 3288604689)) (node (lf 105564995944592) (lf 828753600028393480) (lf 105564995944592) (lf 105564995944592)) (node (lf 123710025212065) (lf 118761215754272) (lf 123710025212065) (lf 123710025212065)) (lf 3408225)) (node (node (lf 119307817394325) (lf 1144037459110920244) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019871287591070) (lf 6493929530858903093260) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 202317388120112) (lf 1044939579503476798) (lf 202317388120112) (lf 202317388120112)) (lf 112155286536203)) (node (node (lf 87046200935750735069642768) (lf 1008911876090396736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175256455500754599946) (lf 6493974571253223391252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17249018081) (lf 1116998269764829248))) (node (node (node (lf 83572548509830) (lf 112155286749212) (lf 83572548509830) (lf 83572548509830)) (node (lf 103915728511117) (lf 5534689829625983565832) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909840411) (lf 1044949472826425366) (lf 52232909840411) (lf 52232909840411)) (lf 3440955)) (node (node (lf 10403094675) (lf 1116987273641639980) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 7453277314084833198088) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1900740) (lf 1044949473765949476) (lf 1900740) (lf 1900740)) (lf 3424633)) (node (node (lf 85232590831888008332066826) (lf 5771952182) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 936836692818788364) (lf 106115288670369) (lf 106115288670369)) (node (lf 958517) (lf 127557845844072) (lf 958517) (lf 958517)) (lf 94563637493771)) (node (node (lf 1008911880453030032) (lf 1117015860944044104) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912724082885) (lf 936839991890591764) (lf 114912724082885) (lf 114912724082885)) (lf 3227913) (lf 136347495596043)))) (node (node (node (node (lf 1204359) (lf 774702702281457688) (lf 1204359) (lf 1204359)) (node (lf 3154436131) (lf 118756383563784) (lf 3154436131) (lf 3154436131)) (node (lf 7449862223) (lf 8191246162823429537812) (lf 7449862223) (lf 7449862223)) (lf 3277079)) (node (node (lf 918813498284261508) (lf 5637734428) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 7305586267904576503816) (lf 12819243183) (lf 12819243183)) (node (lf 123160135155916) (lf 936856484967907354) (lf 123160135155916) (lf 123160135155916)) (lf 3342663)) (node (node (lf 83572884127876) (lf 105558753935412) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844155546) (lf 972886380290555912) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8121032777) (lf 8560181054193896308774) (lf 8121032777) (lf 8121032777)) (lf 83571943604235)) (node (node (lf 2214846491) (lf 864793388674187322) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 114361558466572) (lf 14161633475) (lf 14161633475)) (lf 1153058410315186360) (lf 136348770959412))) (node (node (node (lf 4630683653) (lf 8264979098121896673304) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 101166881873968) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 7231844335302459260950) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211553)) (node (node (lf 1433735) (lf 1144050653250650140) (lf 1433735) (lf 1433735)) (node (lf 35737416605713) (lf 7231844327605877866504) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008928926708908190) (lf 8560081971703559094304) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 18143619768341) (lf 1144026463994478644) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251522628260181950494) (lf 6493920523659648335884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1958095) (lf 8191237171017337569328) (lf 1958095) (lf 1958095)) (lf 981868287690473483)) (node (node (lf 14966579355) (lf 1116994970223034426) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 6051225691885624573972) (lf 113263053914246) (lf 113263053914246)) (lf 141304358953183) (lf 102260353220619))) (node (node (node (lf 1122439) (lf 981879282806915100) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 5534653800828964536328) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104422856248672326) (lf 114361558548502) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375413)) (node (node (lf 14026940557) (lf 9150449846254446313516) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 7453232278088559411208) (lf 3557187619) (lf 3557187619)) (node (lf 141302345490641) (lf 7305658340891777351716) (lf 141302345490641) (lf 141302345490641)) (lf 3539297)) (node (node (lf 101715631349897) (lf 102260219002934) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 6125012663782550487052) (lf 175926223028272) (lf 175926223028272)) (node (lf 974931) (lf 999906881764573252) (lf 974931) (lf 974931)) (lf 5771591691)) (node (node (lf 106113677910169) (lf 9371927879724791709760) (lf 106113677910169) (lf 106113677910169)) (node (lf 13758980291) (lf 936836693355659284) (lf 13758980291) (lf 13758980291)) (lf 3195139) (lf 123151745351691))) (node (node (node (lf 352267) (lf 136347495350300) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 6493920521460625080328) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12765696388194831515674) (lf 6493974574551758274586) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162431)) (node (node (lf 12013723795) (lf 4832280628) (lf 12013723795) (lf 12013723795)) (node (lf 16644513944) (lf 891813890416492552) (lf 16644513944) (lf 16644513944)) (node (lf 15570862244) (lf 936845490656772134) (lf 15570862244) (lf 15570862244)) (lf 3539321)) (node (node (lf 120409073868947) (lf 112155823800374) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933595545776) (lf 936838891842076684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121147447) (lf 936857586895470654) (lf 8121147447) (lf 8121147447)) (lf 1116987273641295883)) (node (node (lf 3422871587) (lf 1144026463994544204) (lf 3422871587) (lf 3422871587)) (node (lf 112713566560397) (lf 7231916391796985692180) (lf 112713566560397) (lf 112713566560397)) (lf 3244301) (lf 136348502523990)))) (node (node (node (node (lf 1597579) (lf 83567715975192) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 792710508485935116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040730831) (lf 1044949472692207636) (lf 16040730831) (lf 16040730831)) (lf 3162395)) (node (node (lf 385041) (lf 112155823800348) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 8191029983444245594120) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701911) (lf 7305649331493499338784) (lf 69825498701911) (lf 69825498701911)) (lf 3244363)) (node (node (lf 10000416900) (lf 1116998268757737524) (lf 10000416900) (lf 10000416900)) (node (lf 12953559213) (lf 118761215557640) (lf 12953559213) (lf 12953559213)) (node (lf 1949866) (lf 1044953871946678310) (lf 1949866) (lf 1949866)) (lf 102263641554955)) (node (node (lf 2080595991) (lf 102260219117626) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 936856484028383244) (lf 46734412161093) (lf 46734412161093)) (lf 1007725) (lf 9328721974))) (node (node (node (lf 13221568645) (lf 9150503878454858579992) (lf 13221568645) (lf 13221568645)) (node (lf 10994520702000933650442) (lf 107764488511556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839167571) (lf 8560009908611962896406) (lf 5839167571) (lf 5839167571)) (lf 3227943)) (node (node (lf 1695919) (lf 1008900880973856812) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 972865489569316872) (lf 4362477585) (lf 4362477585)) (node (lf 1144036915530023070) (lf 118759605141536) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3440987)) (node (node (lf 1261025489527685140) (lf 119852807929908) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200686117039) (lf 7305577262904345001996) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114718415) (lf 118761215885360) (lf 17114718415) (lf 17114718415)) (lf 9060122652)) (node (node (lf 1318945) (lf 9371954898024021098554) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 7231817312605183361044) (lf 57729259970569) (lf 57729259970569)) (lf 140203773386943) (lf 918839882200645643))) (node (node (node (lf 1122313) (lf 4832264220) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 6272523563778688778248) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644833497) (lf 8191210135125922136086) (lf 16644833497) (lf 16644833497)) (lf 3506485)) (node (node (lf 11879587985) (lf 1144008871808401452) (lf 11879587985) (lf 11879587985)) (node (lf 102266595197074) (lf 6494019600652427411464) (lf 102266595197074) (lf 102266595197074)) (node (lf 141302345441489) (lf 7305703376888051138596) (lf 141302345441489) (lf 141302345441489)) (lf 3375473)) (node (node (lf 6789122479188201341064) (lf 1116994970222805046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691421881) (lf 936833394283855884) (lf 106115691421881) (lf 106115691421881)) (node (lf 679987) (lf 999907981276201030) (lf 679987) (lf 679987)) (lf 136348502523932)) (node (node (lf 123705863905425) (lf 1144026463994478664) (lf 123705863905425) (lf 123705863905425)) (node (lf 1679437) (lf 6493992585651732906004) (lf 1679437) (lf 1679437)) (lf 3350935) (lf 112155823800331))) (node (node (node (lf 1400971) (lf 102260219002908) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 7453151213295266594824) (lf 3288719403) (lf 3288719403)) (node (lf 121510733373595) (lf 7453205266386399789082) (lf 121510733373595) (lf 121510733373595)) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 119852807667764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1044936277747367944) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577798343) (lf 909828290939273254) (lf 16577798343) (lf 16577798343)) (lf 3391869)) (node (node (lf 981886983751221386) (lf 5772050486) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9445602263833815416992) (lf 7231871351402665394188) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114800375) (lf 118761216049220) (lf 17114800375) (lf 17114800375)) (lf 9060286516)) (node (node (lf 12013838499) (lf 136347495612500) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 8560081965106489327636) (lf 121510062301325) (lf 121510062301325)) (lf 3162383) (lf 1008926169741606923))))) (node (node (node (node (node (lf 548883) (lf 1144050653250650123) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1144037459110920276) (lf 1351717) (lf 1351717)) (node (lf 990906280989720716) (lf 8560145015501272629268) (lf 990906280989720716) (lf 990906280989720716)) (lf 3326223)) (node (node (lf 80999653353768227677749252) (lf 1144016568389681180) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 5682272789415183171592) (lf 4228243499) (lf 4228243499)) (node (lf 999920078253867162) (lf 828753601236353050) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 46731190542357) (lf 918836583665713204) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124557991190806554) (lf 972881982243979272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130857454583974) (lf 1071957877524906022) (lf 130857454583974) (lf 130857454583974)) (lf 3539325)) (node (node (lf 18143888187405) (lf 119852807929910) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 8560036924712169029644) (lf 5570617411) (lf 5570617411)) (node (lf 1693419988264583272) (lf 1044949476047650886) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 9060401204))) (node (node (node (lf 1089541) (lf 1008889885857579032) (lf 1089541) (lf 1089541)) (node (lf 7046832167) (lf 114359276576790) (lf 7046832167) (lf 7046832167)) (node (lf 16040714439) (lf 7305604289999667413014) (lf 16040714439) (lf 16040714439)) (lf 3326235)) (node (node (lf 1187975) (lf 123151745450012) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 972862191034384392) (lf 3288719405) (lf 3288719405)) (node (lf 105785658228184424395685918) (lf 7231871362397781671968) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490125)) (node (node (lf 84023517546408279848181766) (lf 123151745351732) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 1044953869933412360) (lf 69823350956087) (lf 69823350956087)) (node (lf 892973) (lf 882806693846089776) (lf 892973) (lf 892973)) (lf 83564762955787)) (node (node (lf 6375858207) (lf 1144016568389795898) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 1044953870201847820) (lf 112163408068740) (lf 112163408068740)) (lf 17181671612) (lf 123151745204235))) (node (node (node (lf 13221666949) (lf 9150593950447406153752) (lf 13221666949) (lf 13221666949)) (node (lf 12550758563) (lf 114362497802310) (lf 12550758563) (lf 12550758563)) (node (lf 119860928987282) (lf 936839992024809494) (lf 119860928987282) (lf 119860928987282)) (lf 3244331)) (node (node (lf 3288473613) (lf 94563637575724) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 7453223270889304653832) (lf 97318457409680) (lf 97318457409680)) (node (lf 23623114784) (lf 8191237162221244547104) (lf 23623114784) (lf 23623114784)) (lf 3318163)) (node (node (lf 119307280507017) (lf 1117012562409111604) (lf 119307280507017) (lf 119307280507017)) (node (lf 1144019871287689390) (lf 8559955859918876213260) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1657385143260479536) (lf 891817192172601406) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 9060286492)) (node (node (lf 53330676293661) (lf 918839882871832640) (lf 53330676293661) (lf 53330676293661)) (node (lf 50032947060803) (lf 8559982885914686996500) (lf 50032947060803) (lf 50032947060803)) (lf 17249067257) (lf 105562445103168))) (node (node (node (lf 684626317392527492) (lf 136347495333916) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460059277) (lf 972854494452875272) (lf 103915460059277) (lf 103915460059277)) (node (lf 136354476007576) (lf 8191246163922941165590) (lf 136354476007576) (lf 136354476007576)) (lf 3522871)) (node (node (lf 1812111379) (lf 1008900880974118956) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 7010555456314998652936) (lf 30239992635415) (lf 30239992635415)) (node (lf 9445746397716005126304) (lf 1044936279626416164) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3252619)) (node (node (lf 1269787) (lf 1116998268757737526) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 828750301761896460) (lf 106115557171377) (lf 106115557171377)) (node (lf 16510501042) (lf 122059750834270) (lf 16510501042) (lf 16510501042)) (lf 94561624227851)) (node (node (lf 1008911880453079192) (lf 139646433149000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1495254455082893324) (lf 828753600833699860) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 3383707) (lf 5772050443)))) (node (node (node (node (lf 1204357) (lf 83567715778584) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 1144050653250650198) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 7453376399873705295892) (lf 7449731147) (lf 7449731147)) (lf 3162391)) (node (node (lf 112711552868493) (lf 981890277923356700) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 6493929528659879837704) (lf 7449600047) (lf 7449600047)) (node (lf 15101305051) (lf 891813891624452122) (lf 15101305051) (lf 15101305051)) (lf 3211591)) (node (node (lf 46732801122309) (lf 1144016568389681204) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 972885280778911752) (lf 105015911211163) (lf 105015911211163)) (node (lf 8121032777) (lf 8191237165519779430438) (lf 8121032777) (lf 8121032777)) (lf 3473791)) (node (node (lf 1279038238836817932) (lf 1117015860944044086) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 8191147079233580695564) (lf 14161584323) (lf 14161584323)) (lf 141303956185273) (lf 123154631229492))) (node (node (node (lf 1409392645) (lf 1116976278525100056) (lf 1409392645) (lf 1409392645)) (node (lf 7046832137) (lf 114359947665440) (lf 7046832137) (lf 7046832137)) (node (lf 123159329751244) (lf 6493974572352735019030) (lf 123159329751244) (lf 123159329751244)) (lf 3490077)) (node (node (lf 1302667) (lf 1117012562409111580) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 6493974564656153624584) (lf 401455) (lf 401455)) (node (lf 140202833862863) (lf 7305676353091263610912) (lf 140202833862863) (lf 140202833862863)) (lf 3473749)) (node (node (lf 86871620378758) (lf 981896874993221684) (lf 86871620378758) (lf 86871620378758)) (node (lf 69823216705567) (lf 6051198665889813790732) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523735087) (lf 1044936280431722544) (lf 8523735087) (lf 8523735087)) (lf 83571944095768)) (node (node (lf 14966595743) (lf 1008908577555513402) (lf 14966595743) (lf 14966595743)) (node (lf 98530627489893313900199942) (lf 7231799298206673846292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 14093884496544902529086) (lf 102263910105146))) (node (node (node (lf 188423) (lf 864785690750451740) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 130855843307630) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531287650685190164) (lf 972874286601994262) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3457325)) (node (node (lf 9731940489) (lf 9150422824656682041388) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 7010510420318724866056) (lf 1466419) (lf 1466419)) (node (lf 123710025179345) (lf 1044949473497514016) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 101715094446217) (lf 1144050653250650164) (lf 101715094446217) (lf 101715094446217)) (node (lf 1144019321196232862) (lf 7231799293808627335180) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 958547) (lf 891820490707484740) (lf 958547) (lf 958547)) (lf 9060384796)) (node (node (lf 87046201075363972919820312) (lf 1116998268757901376) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 120410416455883) (lf 828750302298767380) (lf 120410416455883) (lf 120410416455883)) (lf 17249018049) (lf 1144019866924613643))) (node (node (node (lf 1138699) (lf 5637586972) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 5682263782215928414216) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765696389844703002698) (lf 1044953870872936470) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3473723)) (node (node (lf 12013707411) (lf 1144008871808516140) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 936845488643506184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1900708) (lf 828755801064947750) (lf 1900708) (lf 1900708)) (lf 3449251)) (node (node (lf 85232590957989897410068490) (lf 119852807815222) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 972865489837752332) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023543) (lf 1044957171689521246) (lf 2023543) (lf 2023543)) (lf 94567060389932)) (node (node (lf 1335331) (lf 1144050653250650184) (lf 1335331) (lf 1335331)) (node (lf 121510062301387) (lf 972868788909555732) (lf 121510062301387) (lf 121510062301387)) (lf 3260681) (lf 139646433132555)))) (node (node (node (node (lf 1335431) (lf 9150359763266782461976) (lf 1335431) (lf 1335431)) (node (lf 3691307043) (lf 118756383612936) (lf 3691307043) (lf 3691307043)) (node (lf 14027448523) (lf 936859783100186644) (lf 14027448523) (lf 14027448523)) (lf 3293463)) (node (node (lf 918828891648401546) (lf 5771952156) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040468655) (lf 7453160220494521352200) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 936857584479551514) (lf 1826911) (lf 1826911)) (lf 3457353)) (node (node (lf 83572884127876) (lf 105558888153140) (lf 83572884127876) (lf 83572884127876)) (node (lf 846779546229620890) (lf 8560181037701221892104) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2040041) (lf 118761215803430) (lf 2040041) (lf 2040041)) (lf 9059926027)) (node (node (lf 2214846487) (lf 864793388808405050) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1044936278015803404) (lf 1613893) (lf 1613893)) (lf 1040507) (lf 139646432870411))) (node (node (node (lf 9463472261) (lf 9150422813661565763608) (lf 9463472261) (lf 9463472261)) (node (lf 25841543503907) (lf 101166881923120) (lf 25841543503907) (lf 25841543503907)) (node (lf 123159329751184) (lf 7305631311597431685142) (lf 123159329751184) (lf 123159329751184)) (lf 3244321)) (node (node (lf 1695879) (lf 94562832252972) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 7305631303900850290696) (lf 4362477613) (lf 4362477613)) (node (lf 1144037465621479582) (lf 882806692772347936) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3424599)) (node (node (lf 13745439023113) (lf 123151745450036) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405487) (lf 828743704692031500) (lf 106115691405487) (lf 106115691405487)) (node (lf 1958063) (lf 936857585955946544) (lf 1958063) (lf 1958063)) (lf 1008889885857349643)) (node (node (lf 12819095703) (lf 1144016568389910586) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 6125012668180596998164) (lf 57729259987013) (lf 57729259987013)) (lf 141304358887647) (lf 981886979388424203))) (node (node (node (lf 1237127) (lf 1116987273641295900) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 5682227753418909384712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104422856248672278) (lf 118759605059606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391797)) (node (node (lf 10805715081) (lf 94563637723180) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 936839991085285384) (lf 3959873587) (lf 3959873587)) (node (lf 123710025113761) (lf 936839992964333604) (lf 123710025113761) (lf 123710025113761)) (lf 3260783)) (node (node (lf 119307817394313) (lf 102260353220662) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926223028256) (lf 828747003226963980) (lf 175926223028256) (lf 175926223028256)) (node (lf 974899) (lf 1044942878038360132) (lf 974899) (lf 974899)) (lf 119852807454731)) (node (node (lf 123705863954585) (lf 9150593972437638709312) (lf 123705863954585) (lf 123705863954585)) (node (lf 14698520779) (lf 972865490374623252) (lf 14698520779) (lf 14698520779)) (lf 3227907) (lf 136348502523976))) (node (node (node (lf 614411) (lf 139646432886812) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 828743704423596040) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 104576584825607806998102042) (lf 828750302701420570) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309887)) (node (node (lf 14161207443) (lf 112155286749236) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261784) (lf 114361558433800) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577847529) (lf 855785095410728998) (lf 16577847529) (lf 16577847529)) (lf 3187075)) (node (node (lf 837756402512576650) (lf 981896874993221686) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9445602264933595545760) (lf 8560027917512914272268) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523800663) (lf 936857587298123844) (lf 8523800663) (lf 8523800663)) (lf 3624304651)) (node (node (lf 6644097059) (lf 1117004865827684428) (lf 6644097059) (lf 6644097059)) (node (lf 121509793849485) (lf 7305703368091958116372) (lf 121509793849485) (lf 121509793849485)) (lf 3260685) (lf 136347495612427)))) (node (node (node (node (lf 1335443) (lf 918817891967991832) (lf 1335443) (lf 1335443)) (node (lf 95668720124038) (lf 891789700288266252) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198023) (lf 1044953870738718740) (lf 13893198023) (lf 13893198023)) (lf 3195163)) (node (node (lf 647185) (lf 112155958018076) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 5903651732698609958920) (lf 12819226791) (lf 12819226791)) (node (lf 69825364451415) (lf 936838893184253984) (lf 69825364451415) (lf 69825364451415)) (lf 3260747)) (node (node (lf 10201768068) (lf 1144019866924613684) (lf 10201768068) (lf 10201768068)) (node (lf 1564735) (lf 999913475613114376) (lf 1564735) (lf 1564735)) (node (lf 15973564586) (lf 114361558712362) (lf 15973564586) (lf 15973564586)) (lf 105562176487435)) (node (node (lf 4228112411) (lf 102260353335354) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 936857583540027404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 208915397509228) (lf 5637586955))) (node (node (node (lf 10000375941) (lf 1116976278525345816) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 107764488560708) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 828752501456273430) (lf 6107603027) (lf 6107603027)) (lf 3260711)) (node (node (lf 7600842271574581133446) (lf 1116987273641361452) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 8191075019440519381000) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843297) (lf 1044936279357980704) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 119307280507029) (lf 123151745466420) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200686117023) (lf 7453151215494289850380) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114718383) (lf 1044949474571255856) (lf 17114718383) (lf 17114718383)) (lf 3489890315)) (node (node (lf 53328528793629) (lf 9372062984415078187066) (lf 53328528793629) (lf 53328528793629)) (node (lf 1477237857281687620) (lf 7305604288900155785236) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 1153061708850118878) (lf 105558753935371))) (node (node (node (lf 4899086345) (lf 112155286732828) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511147) (lf 6493884492663606050824) (lf 103915728511147) (lf 103915728511147)) (node (lf 15034163352) (lf 7453367393773962166294) (lf 15034163352) (lf 15034163352)) (lf 3522869)) (node (node (lf 14027071633) (lf 918828887621337132) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703204) (lf 7453250292487068925960) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709622460577) (lf 936845490522554404) (lf 123709622460577) (lf 123709622460577)) (lf 3408241)) (node (node (lf 7969714099905612644488) (lf 105557948629046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389105) (lf 972862191302819852) (lf 106115691389105) (lf 106115691389105)) (node (lf 111830139851395718072385586) (lf 1044943977549987910) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136347495137291)) (node (node (lf 123708011454617) (lf 5772050504) (lf 123708011454617) (lf 123708011454617)) (node (lf 42336231399437) (lf 936838892378947604) (lf 42336231399437) (lf 42336231399437)) (lf 3449251) (lf 112155958018059))) (node (node (node (lf 1663115) (lf 102260353220636) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 936830095480487944) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066955) (lf 936836693758312474) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 1220629) (lf 123151745204276) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 7231979435594699227144) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577798311) (lf 114361558679590) (lf 16577798311) (lf 16577798311)) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 119852807913526) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 7305658327697637818380) (lf 1597507) (lf 1597507)) (node (lf 2040055) (lf 999913479639646276) (lf 2040055) (lf 2040055)) (lf 4832264203)) (node (node (lf 11476983971) (lf 1008926169741606996) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 891813891221798932) (lf 121509793800333) (lf 121509793800333)) (lf 3211535) (lf 1117012562409111563))))))
set_option maxRecDepth 524288 in
private def p24227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36de02d8db69b83037c6e043db80fe0f6a04cc0790131092603e82489b5f01f46d7413180ae04c2036c05500d9025603c8094812701e4049409780f2025a095c0570255367603d8d9c82f301ec0bc417780f605da0bec07b02f9372e1c88dca80d300ec0344ee981b638da773c5c90b4d3b961518e549dc704cc7334ee18496084276fc07301ce06040b54edd87f610ca76dc65b0c9f1b8c3274ed9835604be02b812e9daf17446d44e878ba20c746d44e7b833e3a1c73d81ca9d0f067c02882e91d0d3b5601f811e9da7134c0f34ed18b221192767c4d31d9b06bc25d46779bae12ea1bdc6c70ced0dce1bd85a306e51a8633c86a08c3b1bdc30e4ecb80e2031c1288031010d087e02c801f043d3b26072813502453b1e06982ca9d8b01ec0da8ebe9c3f016470f4ec383f23b061508e288c0702a405684bc8147180c0514e9580a23a5275fc0e11d7b106c05f4e3f9c7e022a75dc29705953ae634685e89d6f187c3474eb587ba10ca759ce7b03a13ac61c283cc9d5b03847564eaf8d1e1a6e37c869a9d5b01f414880be9c5f028c71781249d57016414980be9d4f067c0398ea69d5302f41634ea781d20ba47254ea58052022a751c0ad0595181e26f843688bf181c051414d829a117a750c04d0272049274fc0a901720b1a74ec32103953a6e05c80b3043d17f62fe80a29d330e2c1d3411582a6045274bc24b05853a56074819d00ea0bf4174816b1d0e3a4e30986209c4b002c0518e250ba9192636386489d2303ac02b81b902551a2e373868a825b015c09646958cf21a52747c35f059538fe71f80a29d1b01041328e8b83f608422ffc5ff01453a262f685f49d0f03a4091423985fa08e2742c441093211c2732c0591cc93a0e03a82389cc715a47314e8185620d6a73fc32506a939f6386866b8dfe19aa73dc6130c6d39e606e82ca876b016c20c838b076939de022811a9ceb192436385f89ce70a4c1654e718936199a722c07901a609ac7224e6f8dda19fa736c293043d161e2c38e6b8b3e1bac37f86fc9cd3196c321c6e30c85399e02b80eb0259178e2f186b09ccb0a4c70f4e638ae2161a730c70d0d771bfc35d4e5f85720d52376c6ef0dd9181630280a28d571bfc3554e5d8ada0b4c1704e1386aa19a670986689cb70b4c16f4e5985ae0cb41804e578ad20b4c18086690e161ba42c34e55883a02fa71ec0cf1c79394e01d806a9ca302ec727c0bd069d39360f9821c8c7b1b9c31e45ed8dce17b2725c04f014638bc0944e498e1619a2723c0df09be07aa2f9c6f90be516c62f385b09c8b01040494e438c76191637c86449c8306540c180a3011238fe2fe86f70be138f603c80370125177634a80a30bba181a300c60101451a4637386909c770e1422983b29c7303a47164e37807636fa71ac07f1c67105c05f4e319c5e028a716ce2d0145184e37386129c5f184c37386009c5b180c6e981228c1f1bdc3074e2b853e38a602c821e8c471b643114e27833a048a032c05500c9187e37c861e8d1b1bdc3464e258df217fa34fc6230db21a7a320c633039905ee03d817a8c7f02a416146158c2a1b6431f460b8df2182a2edc5db0c81388e32080a30bb61812710c0a901560d3a70fc1f9043d1b862a385e18bc21b8270ec5710b5e386e6d185849bd3004c01182109b4b00f46dd47098b5e179e38485e70df71bec2cf417f80f605fa1a4c5711b490d1e1a480b9068d199e2878de88bcb17943334e039c0619a2100c2010acd178e2f186f29c331bac32bc6ff0cad177e37685df0cfe0d5270bc56b087a112a704c59f098a382437e4e159b9a0092709c5e70cf538462b5843d0d9e1ab42254e0f8af216c2330c70b0cc1383615c8db49c1713043558e098dfe1b32703c5970b61196632c83570bbe19fa702c7091c071c2c32a4e0185c2373e2cf8dcf0cb116262b485889bff12442d34dfd8c5a1ab637786ac8d731ae438586289bf715f42e04df98d7e1b4c3384df78e161ae26fac6a90d6b1c2c35a4df38c5a37c637786589bdf15ec09084569bdb0a6c1244deb89220f5c20046dd8b2e16b42a287090e161b726f4c5850873130437686ef0d9d10be21780ad0871379e2e385949bcb15e419382ec9bc715ac21e84489bc3003c01083a684c707ec131824880d701540354db9872236e26efc31b062d377605480ad096919d637b86749bb7172c6ecc31d0b4d375e05680bb03c9375602d83b48d271a4c6e9c6d90c2913f627e85669ba306e40984dcf8dde1c026e6c1fd0acd372e02d841f0769119e2c8815908cd372624984029b8f06bc25a4dc591da0c6c4da4dc380420472033c0d700aa055c03341ed8926101a0f3c1ed0152079a6e0c4d7083610da034c05501b201a26dfc05500d136f606e836d059536e603f841f07b5138627084db0b4d132e26a84cb0b4d12de03f838d1b7112ce25b80bb096536ee02a80db00d136e61f6841707b536de20c83b49b6b167c1aa86fd0dfe19f26d9c46f1b63167c35c870b0df536be0ff82489b5b09546d5c59f0c9e1b8c3814da98926169a6d3c5690ae2165c284850b0a1a14ac6d2c5870b5e368e3748da18e161c226cfc5690ae616226cec0fb02f1366e2b485150b1536662b485750b11365e29382b70a9936562cd82d706420bfa6c9c599093211042374d918a4a0f8a6c7c2b70a4e09522c2c5690b09) (q (ReplayFast.packedGroup 6 0x403621f844aa0171974358844aa01319743588e16a00f15ec090810708ae37d422550058896400e17090018cbe1aca7ffc6c909893ff637285e10a891b8637086e49ff71b942f085489ff3166c3514fed8cbe3fb27fbc07f00fa14827fac2d31c012d760c3818116b93fce2f086e49f033e042ec4ff19f3611227f7c5a506f93fb637a858496df06145b742038406159a7f5c07504fa18127f4c4bb015210d2757c40b070a0ecc75783cc9fcf038421a4fe580a207c42e94fe3881e0e141d94fe181d238ba7efc077081a17f27eec22f1a093f6e06380cd14b13f660d9830f02ed3f5e06e81ad835a02fa7eac0dd1fa706bc05f4fd1883210ca7e7c29104ba3f360fd82489f9710fc2384fc99f6e02fc03d83169f8f0adc6da4fc58a8e3f0e2f086f09f8339842384fbf88da0f2273ac1f3010e39d47414fbd8c4617dc0444fbb833a03a40b54fb98d921c027dbc07d053602fa7dac4cd03d105fe07c817e9c5f013c7174fb3809200927d8c5c90b7d3ebe160831d011e09d2718c1b101e604c2093c1971c62049a7d6c1b3061e0a6c1a242cd861e37b2162c2cd01560b1233fcdf10cfd3eae21984e6823f173c2d34119823e003c08c4fa9872e1122131c29d04c53e9e318818e9f4b15b43724fa38dca17842a64fa180860fd47cfc38d074d3e76168865f05bd3e6e358870088ef127c23b4f99887a3e5e35584489f2b0c941814f938a4a17627aec5251eb93e46248857107ae121428d852b092e16b21c7c4ef09da01241c783a69f1f19b46f88e5c9f1b090c6ef4f8b8d5a19b27b8c4911ee13e26355849d1f0f1b342604f85893611ca7c1c07300ee3d4421f86bd1f031ab42254f7f8ae216227bec52507cd3dee03880750566095a7bcc31b0b4d39be73783569eef1bb46cc4f75856e095a7b9c10d031d3dc61eb84849edf0c247954f6d863e0d5a7b5ce490c513da6121851c9ecf167c2a985889ecb1bec1698e4906093d8e18c85a69ec3090c1894f5f85a60c127aec07700e20f9a7adce6b0b113d6603980711eaf071c0c64f558a1a0e5c2764f538ba2169a183c2d7065a0c1a7a8c43f08e93d3e00782109e9b12442454f0783963c1c0434f4b8086025275ec1af01be3af2349c04f08a61be434981289e93061c0434f4785020d4c1984f4585020d4c302837b06613d0e06383df0066022a7a0c0c707be00cc3854f3f805a0ee41d88eb900c53cf669c8d33877234ca79dc03701293ce603d84af095602fc79bc01502f13cd60d880f302ed3cce0438f0703993cc606c8f2f807a36fa796c1a305d2048a795c17702f603ec2424f29858e02f42194f2781c20b1a792c46909693c8e2e685a69e430e4c2b34f1f89be10ba1b8c29506be3c721b5c37106d6169a78ec0e1059539660c181ca836f015c0db80be8db7011472c86da9e370d9c2d34e899d12022278cc5390b7d190630786409e2f0a5c1614f15852e0b1a789c0bd08613c4619c80be9e1f0a540dd8ebe9dcb06dc02b8ee49e1b04ac785c0211ba93c260e680891e0f17cc31a4f058c1a17d2781c4251ba93c0616982fe9dff02ac05483449dfb1824319811103963bee16f86570cfa0d5277cc26f0b4d3bde16b83011c921bea77ac38b1ba93bce2c884629de3114c0944eef8bfa1902764c4cf086d3a4e0928e9302d93ac600b82109d4f0bec1a24ea58b7a12ea750c4bf08b9396600f811c9caf03a40ca85f10bee187431c816b03960bec1a883449c9b192411d4e41871e159a2f3c5e70b5938fe01c80649c771c0470ec6c909811a9e35387009c1f03ac0954dd1887e0e742244dc38026370a385c0711c7d16c62cb85b08e0f15d472b4705818a390211cc07504711c0e03b8eb08dff0a2c75346fd80a6393237cc40d1c750d262cb83488def065c76446ef832e3a82373c0711d491b8e2cd8e588db7011410846d98b2e3872369c5971c1d1b4602b8dd080c7013403144778b3211da239c59908e511be2cc846e82d701cc0b5408b80e2022a11dc075047505b6039816c82df01cc0b743b180a60ec2043c071010d0f2e03b83ca875f014c1d743b380a60eca10ec051043904a60278128824b013c0924127809e049a091c04f02450f2603b83c8811301c404442e38ada0b8a170c56d05c10b962b682e4889f15ac227444d8ad61132225c56b08950b7e2b682de847b01d411e43cd80ee0f322d6c5970b590bfe2cd82fe88eb166423a44718b3211c2183c59b060d0c162cd83048607166c18143018b360c022c5c5690b1511262b584488b5f165c2d745b38b2e16ca35bc6ef0d6d199637786648d471bfc37e46998dfe1a8a326c6ff0c9918ae37f862a8baf1b9c2eb460d8dce18322fec6f70bf9174e37b85d28d0f1bdc34c46858d0e1a12339c6870ce5197e343865e8ca71a1c32946318d0e18c2364c6d30da11afe36986be8d631b4c35846a78da61a9a317c6d30c5d1a9637186a48d2f1b8c34b455f8e16157a33cc6790d911b1e36386da8d8b1b6436246398db218e22eac6f90ba91a2637c86888b3f1c1c2cf47018e0a167a37ec6fd0b3d1b96381859e8bb31c042cf455f8dca157a005c5d90015175e2eb800a8bab175400545d38ba6002a776c2fd033e0a1c1984e2781d2013c7134edf832a3b7a775c0cf006e0192736c0591cd9396e2b68e5a9d0b16647424ded80fa37b2131c07d04c5) (ReplayFast.packedGroup 6 0x7dc1b582bd0ff2415c65e83b907762fbc84881f7197a0dac15e87f920ae0ee41dd8bef0ede08945fd476f88a6125c05b80a71b1210cc3b78d3297df125c05b80a700b2015c5f78c491a1a34746c484531b2d32f602d80591a260dac02d8cbd1a71365e3b78432997b089415e4b278b0a285e70c82e0942b02d405985d10b920d323fcc2bd06d60164680858f844a34b215ec05515f2415c65e836b03ee125c02d805700aa36245788b15153610440d28453164e01542868721142a016456c8a1700ae2a6c02d8b150096169c1b484e10b1e17243e18abd0fea1fe415e835305ce1b62593c05500b22b641b58af1044e2c9a3b7c4eb07f609e43b785a70a1a163c2e885c90fea1f0c3fc8d971f86398a6c4c5a3029613921b4c5d10b4e0da42724cbd80aa2a021b5c1f7197a0dac6b2836720c10dae2d18497016e02d4053843709ca0dac78e4cbd83ee01546c48af91aca02dc053805b086e356c6b2805700aa315c22984e102c632f439950a3a13e42826c4c5a706de41826bccd79077a3622850c0551639427e1dd8d8c9a6708946995091844a350a839c05920e53c161118ce88f9b0adc3e64d8b854a089466a4cdd8446337226ac5d1016a350426a90611a7935066a08d8a8297052c8344d738032003424983a69a6b0c6c0bb4ce386ce3c72610cfed2039305605a80a7058d07de84581f6981b33fc1dd8be19ad213ac5f04bf19ae60dc469a4be382a641a25f0c22319c5157e2ab82e083ef07dc02d855f18212f7e37586ab089d2a0e00c800d074d157e02d81f7182a415c2678c1283ef02dc05381f70776157c60f8c1d1d9230822afc1f7212207dc1dc80590abe2a0c5f68bdf18112a0e2678c0b00b213ac5f0455f80b22fc460684eb04462f8a1c4c0b7014e10ca175c1831e0907de02a8a83214207dc3858465150107de02a909f150107d60fb81f50abd0b9e14686010d220ecc0038389070e392c17582e70b0a157c37450a180aa29dc8508a7102b22a02850c0551506015c0de815f2102427e2678a7ea13b10dc53f509b876e2c3284cc69b0c75425e68b8d7d19d713ac1118ceaa12b10dc60e50938cae0b9283fc0b3014e41fa848c3b920ae302402c8bed17bf13ac1118bdea11f356c1dd8d6c997b315c09c8cbca11b35646a8c3b91aa1358666c8d60a1170054006811c9e0b01c401480890bea17c430985fd0432048a63dc1871e092d6e5ad8c7b030a2daa5adc18703022d6a844c55d0aae1152843c05b00ae30dc09b8bd2a10b15c42d6508387ae146a093c2e90516049a2eec5dd07654206385845ca0ff05640f5507d870a0f227f0c19d1fc13cde0598f36864710fc22486a91bee392423881811dbe072c19182fea0f71bac32b82dea0f30ba47164a6fa0ee29c4529818314dd41de83b8a59030a2a7a83bc1870302295a782c0891e0a044a6f3c57d1bcd30c602b805518612c5e2898b1697c32fbc1118be0a0eb0b4477d4f3f85720d6a679c3811e7d335602d805900aa2b4c66a822b19e541ae02c805515ae335c1158cf48e171c2c83580b7016a029c02c8055059610dc58e90739a2e41c61128d3ca0d741ac38585cf016e02cc25d857d20df145c2c94c4f844a313a835c70b20d5350678e8d40a0db015459247878f421e1c112822305d20b9c77d506b816e029c21b8d8a986330c48358a7700ae015409a8a90a0d7015c6188055156130c6618813902762eb2618cbcf026e30c2094c21d0c2a04a2834c015001a046a82cc13718a92c2602b8055153a0ba45844d1f8fca04243c3470ba0d2164438580b7016612ec82c458d8b1a347a834c05b00b21df62bf85088e8f1aac70b8747021a1df270ece1d0e211c4e1aa86850e25419e32b82e0a0cb016c02c83bb04523442831caab044e2aba830c0b5014e0b2a82fc229045e328a82ec33b17fb0c641bc472b8e7a1caa53acbfd14ea08a45f2505ba0023972676cd19044633b26b0c05900aa2b34678822b19a53366112822319b11c2e6b0870b20b135862be85911a3f016c02c85088e1702dc05984b50b8e029c82d843700aa2bdc02d8d5900ae315405a80a7009600640068225044634ac67182cb058e0974135824b063a347c5ca85a7050a00a4061849108f211ec1d38d611922354420583df033a1c2a82dc0b7014e016421b8cfea0b3359c82bc0b7014e10da6fac43d20aa37d46f750558212385a7a3c1991e8d01ae01e806aa0a732d41128caca0a314d4281504f87ea41361c683daa0970a0c063860084030804714504988da05ba823c07500e62b841878aa4a08b06740748128a08712046dc5041850a0872749c19d01d2060409a8e92a07f033c6df503d83c210b4273478380ae0154397c1df02bd1cae392872f021a1caa39ec7830e7a04243a74783820e04143c1503b8d72063281cc5810b7d40de2e88dd8a06b15542ab900484c71484131851aa0670f5c2024f9f89de13b40248f9ea06308fc28e502f8a52021437286a507d51a9e3538d90a05b010c04c4dcf8ada373a815cacd19f20ee467d50298afe409e2e78594a04b041c70b502385ba159a810c1df02c12eee5e78bbb03062cda80fc2d1020a0b8280ec2d105c1406e5e48183165d0d262b4832d06913e9e7d3859e9b9f373c72d50198dd6195c72d50178aea404a80ac5750b36404e2b48f5aa0231434277500f8212))) (q (ReplayFast.packedGroup 6 0x15c0fa8197032a06640cd8c53184e316c6338a3d1e6e0d74184834b095610da51ec1f5032e015c02d819b18ce132c82b41f5816e029c0fa8436943f184c07286f7042e175a38bcd8b00b62c020fac127022a029c0068a9503ea1c5c04a83fb012609bc279471794e204ec02a80ff00ae11640af872488b3136451f41f5824e045409d802b0c6a17cc07f805b00b2015c02a804b147a29ec392871702be116c3a787530eba15ac21e85730a2a161437886e90d2e1ad41df8459073a0e6c07287e50baa2dfc50f81f4947b049c08a80c9005618d42f980b7014e29f451e8eb501112c0666e8cd495d700347584ad3816a029c55bcc0b058528f62d2805b016a01645c98b7f044a28f45c64a7d816a02cc053805b00b200540c38b5b16fe05dc1128319063629f254ac4bf024e045409d80c9016a02cc053805b002a07340e8818706a229c45ad817714f60c6c1848b9906a629f61618b8c94f702cc00a805b022a049c5388b5b02f2123c0c3805b0b4e13745d04a7194e2029c0068095092603fc02b8055147e29e60af872a94e3029c0068093030202cc02d8059002a09bc18d81771906088c64447e5830e1f92536c07503e617523fac02f0fcb031404447cd8c1a18823d4c30902ed049e02a805b024e2c4a3b9c5cd1b51052e0c38f08824f049c02d8055162d049e02a805b024e052c58a42e7805e031463d414b8a1a015402d8af507821a5c378858b00aa016c2c884dd014e02dc219849300ae2a5402c8ad30f520ba4580837115d6169c05a80b306ba0d143e6831b0ee5049e02a805b20ae2c4a08ac0b7014e045421b82e700aa2bdc09382e7029607da15ec055157507de02d80551626426c590414b94fa0af40a98ed1022b0b9c09382bd03ee016c02a87f5022a1f945368ab7029629ea536c05514da29e40a58ab494db015453684df17c629c2536c381082202d402a804b14fa2a0455d8153034a114c76a8a651b7a2bbc5368695076529b6038827f018e117a3f2c11505ce0af402a8ab109be2bda08ac2e700aa1f9417382bd00b6015408a8be314f528fe26e85a6822b0af41738a3f002a003426c811514f928fe0fb82bd024e0b9c51f85a709ba2a042298a6c9503015c02a8a9894db049c17382bd147e169c26e8a7d0ba229b253ec05514fd29b63e181530e6607043a94a3f947e01541db8be314f128fe02a84f3147e422c5424a3f8b4a003400b8591042240dc1794a3d98163c723fac2e7057a016402a8acd17c629ca173c2bd00b6016417387f519f62f8c5f547f585ce0af402d87f5147a2a0426c80b500b62f8c5368c0b147d29b678e8a3f844a2fda51ed0570feb0b9c15e805b1ab22f8c608472184a2022a382c4df20ad0b9e03082e686d709fc38242e787760ee40fb8127057a02dc053805b14da0dac846843700b233e451f8a3d08a60694208804b09be1ccc65b845b01921c8411287f505ce162c7e1854a86d70af409383b906d601645d6815317d229f42498c0d044a2fd25d6c1f7057a049c1dc8a6d1753114c3994a7da0ae3022536c057002a00346288115175d0dae1dc812703ee02dc053805706d601843998453086631821b5c2bd024e0ee41b58153024e02dc053805b086642321b5c0b7014e10cc6044127803200341d3836b057a00540068115024d119e02b80550336069454442eb8d0a0d52093c3dd03ee2eb4208836b057a125c05980590096119c2498a6d034a114c5d48a7d077630745f983ed07f6137c26e8c19168e2f642d38077018604e41758127178e3dbc6034a7d87ba104402a804b14fe0fb453e86f9070a1a3c1e5c69b07952ea60fb8bad057a0dac2338a6d08a60e5c286859117520f0c34b86f10b161fd25d4c36b1752119a5d9cb311757089459a4ba9892630342758ba900b208941158bda975301645f2822317b929b624980b500ae2ecc26e85a714da338c5d54a6d80ae01545368059044a2ea2233c1f7175a10441b582bd00b2015c5ef83bb17fe415c5d98bed034a119c5a083ff181a08945fc4467a0ae30145fc8467181b4184605c36f1e35119e02c8bed00ae2ecc1ee80b300960054248846702f22f541758bc2980b01641128bec97ff02dc053909497bf015405b80a721392eb602d8bad17be30425fdc59102b2118a5f7c35f20c12f7e1b58be305792ec62f1858a975b0dac15e81f720ae2f8c26c805b09ba169c26f8019001a2f4c1d3805500b629ec02b8bb1034a01645f584970166012c1ee83ed07f6303c59e8077081a0bac5df8f2b00aa016c53d80c900ae2ec402c8beb016a029c02582fb06320c6c18482c9180a2fdc1748f4485d704e406482ea86d7016c1b58a81a1162ffa3fcc65f05c90dae02a836b0fcb422c53b436b83ee0dac15e80b7014e015c1dd87f91502316422987e5086d2a063fc83bb06d60af40fb805900ae13ac82b87e508a6310c1118c3e8fcb0e5c834845b0fca1fd45ef858a8ff30dac02a82bd03ee02dc0538057175a114c21b84df02ba30c4399436b80aa01641b58c0d15ed0dae02d8d58857b0af400c8015001a0dac24983a7023a1fe21b5c36b057a02dc053843107f2422c3fcc05b00aa2a0460983b918150bae07482ea86d7016c6c190a300b242841dc9096857b01541b582bd20e62c723b7c2251a6d0af61b581f700ae0af43fc9057197a0ee41dd8bef189e) (q (ReplayFast.packedGroup 6 0xcc425384d504c20da468c8d0b181a13ac8354369844a0da411184da86d308941dd83691a7e09ac5694369877213ac60682251a6109861dc83bb06d209845ce84eb174909861dd83b900b219e41308d188cf3061c03880c90056012c00680170cf218442f98ee1010d19e60cb80c90056039437b86ef0432085c1d583ad1c490da61dd805906d233b226dcc0d19bd13561dc83bb00b21352253c115024e085409b833107760ee40ac813300b2129c26accc51956333c2758223193d129e09383bb026e045407284a707fe13540fa908089ab006400683a707ba00ac02c86110be61f945c18ba5044613ac5ba44a7826e085409383b9077636041b4c59108b90cc61dc8159016e02cc00c80150662123c2498d73099205e41ed8cc51afe32546bd845308da3a4a198c3b907760cc4253906100b20da2253c05918160da669f8d3119ea13ac1118cde86630eec1dc82a500b2089468c906b04c313ac68541eb888e159a09bc11501fe01640f5826106d2345c09b878320c241c209bc261024e07ac1dc83691afa35cc02c8d17022a04dc10a8ba9094e13a426a83311a79135602c82251a2d129e11284d486d304541b484a689af061c0c08b5e894f015407f805714f10da6130812703d6045409b821509b6135c25383690e66114c33c44a7822a03fc130878309ae12fc09381eb026e03942538679816a016468d82251a81129e05a80b300b20694208845303ea1f0c30c86790f42129c2d48327069a1e1c6844261816e029c21b812703d60ee46be80591a2e33ac85141eb822a049c07f805700aa07ac373815f04c20eb4399426183d6015408a80ff00ae1b9c0af8715157a016456c8215024e09841748b072142065c02c805515b2039405b80a700960dc4578827f019a028c717863908a641b421b80b50166029c02a84bf03a207341a88181069a3ce455342618e2a065c02a805915b2039405a80a700961bdc30887531c5a03140668b1d14ce2bc43b78b0f070200d45368ae304c20b1a3a9c05900aa2b6413f828b15e22fbc58346e780aa2c740f58127022a02dc05386e7086d1c2e36486828dcf039405980a700aa005400684bf09ae2c940d2841108a607d430c86790ea6128c2348179154e06142368a67163611961f8809483d7015409381150166029c0998135157a2c7423281eb09ae2c942298d1e88cb1b9c82b4215822a015410a84650e1604dc57c470b88ca015c62b4465822a03fc10a8c3100aa015c2328a910e0a4162232c11501fe08546188133024e015409b8a1f08a62bec269870b08c9287e10a8d1f0229085602a821515ee02dc0538a1f086d086e017807101ca065c3f280c50bea17c430985d70bfa086c0914a1f943e085402a84df15f1287e02a8057042a2a44093811501fe05743998af908a6133c57d476f816e029c76e421580be08521ffc019001a0ffc1d34215824e0eec02d8059042a42345f08cfe842b049c1dc80b7016a029c02c82151aa633e41128d270e4b0b1c78e843709b240da10ac2150c8e13ac6b04647816e02d40538f1d086610dc16383f9206d085609383bb016e029c10a8d630bf30fb42194215824e0eec08a80591a0a0894697822319ce015c62c80e500b6423c015804b00ee102c1c282150c221c1465f86f7032e287c10c8600842b015c62c80591a0a02d4053804b0baa29b410b82151a4238b412e819703460b0c65f83651a9907d60d284530249049e2fc805b024e07d405b80a70c0e35622fcc05b1ab6049e0fa805b066217e469c85f90c8e049a38bc019001a0fb41d345f98bf2049c0fa83310e0a1c94275871684a30944043472b834a048a392c33100b601648328d15044a34ea2fcc1f5024e016c2fc8d790e0a0e622fcc12700b607d42fc8bfb1b051b9e0ef872a8bf3415c26b84db0e0a0da42fc464780b6016432345f98662016c02c85f91e7a191e1128d128bf3137c83f43999aee0ef46c3433186da41820fac127022a016c02c81f5197232a43928cb30662305413585f88663016c02c8ca900562dac0618331073217d4043824b15d617e61118c9c8733016c02b8c3701ca016465480ff210e184c7968cc106e23322198c05b16d6015c61b80e500b232a407f9087005602d405980a7002a2d6c0bb82fb0bf233040d1828b05d23cb430b822306f6327419883510586092c12e8399195d17e600a80b302ee0bec05a80a700b60d7c7ec8caf1d2e0e6602c805b195207cc14280c300e2012c74186470c92175c2fc82230dce08a464e8399199613ac6614725824e07d402c805b044a32a20fac1f50e4a1dbc0934725854a29c40fa8127022a04ec06480ff00b6016402b805500961c940ae8a7b1a22319464b8a951f760bec580835106be39ec6ba4b01827600ac02b805b18ca016468880c9016a02cc053822319d20b0c1358fcf04962e7c69180871d2a395c6ba4a95832e039409d80c90056188430e860d0c26088c0888f2d0dee0b4477e4a7d887a15cc2c28f970dd529ee0938115002a02cc0bb82fb00b601646888a7b05160a146ba8fd91a4529ee02d80591a220324015800d002e088c6748211049609ac12e8b9f1cea348a538c1f5024e045402d8059030e34445cf876f1c8a3c123b7c05b00b21dbc6884a3f816a02cc1848344947b02cc0538015001a34d404941f5816e02d405980a700b6) (ReplayFast.packedGroup 6 0x28400b4323887e112215ec6ab0d9a131a00bc137042a163400b8463026d09862d68da30b1107de017814a814316442318017826e045410a812704c2005c0fb80a0843717c41c28fe481430564099805900aa012c00c800d04360af456b8abb01420f741d342bd84360e5c0ac813315060f7419882bc859b3ee426342bd805e01c4072805900aa012c15e8aab15962b540cb8187018a1f94205838518f617d42f885f70c1a184c2eb861d0d0e17f431c811103ea0b541e4827d06450af60408055009602845578ab91fb609fc2058385057a069455f84cf21010af602580a1005e020403880e500aa005471682bd05d217cc5368ab301122ab47ec9076814300bc03880e5032e031405087e48437056409980e5016e02cc02c80550096086c3b78a8314c6296452d83dd00ee102c1c281970662297c066827f0cf20af4229869b14d20f24145c4cf1e49086e0ac8055157629941ff821b181a2bba10dc3ff032e015458c840b00ee016456b813301ca012c066827f0cf21864716845305d22c1484084bf142a07340e8818106a2169c51f8aa483ef005c00c800d074e005c10a83f3181a07da050c5f50be6184c15e812501420eac10d41f7802e0fd438b826100aa07dc0388a6483ef005c09b871704c208540ac80551576005c1fa83dd0e2e098402a81f714c909ae240817883ef065c1308133022a0394093805900aa012c0c380c50fea17cc15e8ad704fe2bba00bc261026e085408a812704d607dc00b9057026605641b1828b01ca12fc26782cd070200d41c4819700aa0f741f88465013e10440a58a6888cb016402a804b08ca2b2c10d8a5e88cb065c072805900aa03340a58a5b0c1229a2166c19700b201545688ae9162209fc0668453082238ba145c0e5014e016402a800d15562abc13f9057099e2afc0d2841108a638bc2328fda802f049c09b826103ee0d8c135821502b204cc08a80e500b201540258017059a102c1c2828b15a22ad45748aff04fe065c06690788517039402c8055009600d41458aab155e2acc13f81a31e5a0ba471686111fb6175453681f1155a3a34554428b806a039402c80550096065c26d8ae715963cb4174828b0c2238b42ea8a6d018a07c456e8a5f1d1a2b0a26dc197076e039402c80550096033426d8adb159e16441a982810c323a840e844db819a065c07280b7014e012c13f8e2d0cf2114c7648b08859b016402a804b15722b545768b03032e033413f83530c32074425f9056802f049c09b826103ee0d8c135821502b204cc08a80e5016a016402a804b002e136c55c8ad516162bb40cb8381006a033413f82bd0c3e17cc2ea8a6d03e22b7c5638617059a092455182fb03023eea30bc24b04ca3d2453144db842a049c09b826103ee09ac08a80b50166102c26d835d0c2e0d14053800d0636024a30bc5a506c6056409980e5016e029c02c8055080a10c4267861715a22ba4588827f08a62ad433cc197019a38ba30bc5a5080a02cc00a87a900aa41dc3a7839d0e95136e09b84db03ed18260d28453019a09fc717436386c6136e05b80a706d3116421b436380e601c403a80b300aa00541b18a5714ba0c2c0bb436380e601dc0538055001a28f404a83f115450af630884db0bfd07de093826100aa09ac5778137042a04543048a650dde0da413f8159057a03340cb813301ca02cc02a801503ee3cb417486170c260dec31b8f4703960bec0c08177154907de02a8b0d006a0e040fb859102b20af40cb8369213604cc072804b160a19e41b186e70396186402a8b05142601cc39190470e361c64383871c8dcf015405980a7002a00340c08093012a13cc5528ef9092205e233cc19701ca0154025871f0c3207440e584bf0dce19e45708a6d0bfd1bbe02a826104d60ae457746e780aa00540c08fd915491826093826106d201541358aef04fe04dc10a8159057a03340cb8133022a03940258071005e061c30c81cd039612fc1a98b0d160a0e0433c85fd043618241ce81128cf3015405b80b3082610445918ea5163d186631b86330c2617f426dc3ad024909ae1308137042a0564099811500aa0cc415e8197182a4184279824b06a209ac532802f09ab061c253c0c51e0d0da602c805515ad0cc605b80b5014e1c92130c33104c2049c1dd83b9026e08540ac805906d232b465384eb1932191c1158ca286d3098409b8215016e02d405383691e3a10dc26c8c0a86d30cc409b8215024e0da40ac8225077632d411184eb19350da61988127077204dc10a8159044a32c2198c261026e02dc053833109b210da198c261024e0eec1dc8115026e085405b80a70662089421b8197019200ac09980e5016a006400684bf099e13742538369074e0f740a584d503ea3cb45cd8371171d135606480b5014e184c31b81d104460d441658b9109d62dca1b4c19701ca0da43098637039a07440c383511e3a2e2a253c4bf032e032405a80a7001a1dbc1b486130c6e0744111835101260b2c77c8cda86d307d47968bf0866303241308127077204540158133026e415c26e8331014e003404a809307f63be42794331826e133c25f8197022a0394093805906622df468781870c8207d2198c137099e12fc0cb811501ca049c02c804b003200341d383dd07da052c5c08b8503ea186434a86f884c3049c1dd83b9022a04dc10a815900b2)))) (q (q (ReplayFast.packedGroup 6 0x151a5ecc0ad09752f1e1ce8de2975f125c2604bad8a5616fa5d4c2d116d52e9624b85c297430b442ec8b9f9be22c7a5cdc6a50d5d2e6621c8588972736c47e54b8f8022008c1d34b8d8aaa2b525a8cb510cbe0b7c2ad85571eb52e161d184f29707149c2c34b818af216ba5bfc2d10aea0bb25bec2b106a92dd615988ea951f2dbc18945079baa141a2c7cd010b1e2be24a1ce8509322a3a47dc5750ae623ea49ec93d129212644a1493d893a126c49e47198ad21c625b9c07b00fa0c525b7c2d905b600925b5c56d1c012d7e19d837696a31bd47b34b4f8b960cec2e14b4d89322a3c6c94b4b809e38e2592c2cf05bd1c4e38985ae96473f147314b1f84160b7a58dc5090a0a109c6ea4b19893e16b2237c44108dd2c5e1058aca95d7166457543e7810a0f9a58ac6b70d792b462e38ad0962300fc0494b0f8c9a1baa586cd7f1b0a0ee458f418b8386062a585ccff044a2bda2c3c5690b0d0fbe168810507de063a584c0851ead2c1e2b68ac296070c9c6da4b01864e41d257fc44113f92bb62b586a295d3197c5744aeb887e2b52574c55705bd2b9e11a82769567071c5594ae3a006113a570c49d0b592b7e0e3835a95bb1a147404adb840e13ba56cc43d20164072241c4830acd2b562b58ff0901f04244074aa395463662569d00320a92b462be85be959f010404c4acb85a20b7a563c3950acd1fe63fc859e823f0c6408f43e9810a0fa2561cf9d0b3d2afe6d58258957b04345314ab98082025255bc2d115592ad6152827094c740d45314ab3864e1962557c45d1a012ab610382de955711140ba84869553197432f86b10b3e1564226471f821a1c7c226436b86d6170a553c97f064e280a552cddf062606cc0bc4aa385a241ea54ec10d1f052a6e6fe8e16952f15fc28547e58fca1622237c49f08dd16c62bb849f0b612a5618e811e9527171c39947d7801a1f5a548c1b306951c2e385835a951f1aec7c34a8d82120b82545c579064e16ba541c5cb0b7d2a067018f0094f7166c2b68ff494f316042854a71871a13b2536c50f0b0929a60d880f302f1299e10384f294c7162452ec6eb0cae1aac3904a59840e295e1cb84f294ab037c21b4a3fa0f6162a32cc6592039157e35185d90dd637c42af8584942b145c50a4a3d8e9e112a50fc51709d9285e7cd844c942b15fc2814a139be20b923fac911064e23d23f2d0930dd51f467af8e031cb50af608681c7057a385a3e1c2d1021a285c6cc47a9874a083c27947a183be118a3c3c5690ad624e23c1cdf120391dbe2cb86a30dd6398a3a9c10d089e1d3e80082e48e9700343e8473d821a071c5eb47338afa170a392c0ed02391c8e0d481e88e43112c38fc55d05c11c762cd8f648e3715ac0868fa68e3339ac2c54717818a3cca383c59b0e0d04de066813683ef03140fb4715a0be414a382c07120951bf620d8fe88d270694349403180621c8237cc3bb21351bde0d090488ddf124481946e7835e3ed234fc2951fad191e21e90068c3300bc7a44477888211da11cc2870471185e20587028c130a2437e45e380a61be2050c1570141015e0da805684d706d413545d5805e1f922c6c0cb1fb5136e19386d2806f00dc81f44d78b8e37ea25cc2991b5d119e0a18dd688cb01cc03a8f5e87ff10a414e80be87f3109477a43ef9be60b821c4c5970b3220021b5c56306250d8e2f18d9e86bb145c2828503053e109477a8e1f09e10cc66d5825686130cec2e042518a9a3f0c2c5421b81aa025a10ac1f32081069e2e485c2808b011408e414b89ae2dbc6404115822a2c72093c0d90595045684f8d82819f051c77540b5819e3cea059c5711c3616b2053c34f069a0c6418b40a181ae01b202bc421090212e2025c3d50a3500661218270802f0364036400d80ae003402c8017024e00646248c6b0772318c3238c4e8033015c02a8a9a801b015c02a8017042a049c05a804b001a2a243828a98801b02dc0538019001a069c1dc835d0166029c02b80a1187205640f240a180ae1c141fc8c34809702d402b8017042a049c08a8059029600ac1dc83bb04a20d8c02590570611012e1ee805700b2012c2488f3701420fe41f78c45169e309462f833100e2102c1b58c4a81430f7402c80570142311c6368b5118520fcc27580710fca039c634821b18810d8e128835d07fe0ff4050435d816e029c21b805700b20c266238c0d044a3132128c0b7014e006400681a788620e9c050414b80aa005c02b80b520ae2a6209bc18704a102d600b8215024e045409b836308b2133c26f80b50166015c0a581a7032a06640cd8c2b061231720d3c057016a02cc61d81a1034e308c619830986120d741a2414b89be015c02c814b185a0cc41128c2e82970ee402c805702960e246228331044a312a1c4c05700b21dbc5a58331044a2d320a5c13b019200ac25f814b07ba0e221b1c137099e137c02b8055002e049c08a8a89153a119c22c846506c62952232c41100ae0154053800d0ede025451e8a9307ba0fc45438381152e039c0c0846d07921a7c0b6436380ae015400b813709be133c54e84671512136425f8115005e03140c3836304961cf4799436380aa005c02b8059151a085405a80a715d62a2c1108ab7151d04de02b801700aa2a6409380170142015c02c83bb18da311c27582231881028602b8a810772318200bc137042a) (q (ReplayFast.packedGroup 6 0x2bf238ac71520c62b0253ac15b1a7529ce53a8a73150a08945f94a7397ca089c5394c63864e318a4e9c98513660c844e849b7936e262c19089d284b314a412c416b8b2e166c4d340e981d217d42f885f70c26187431c8e271d3a05aa6c0c3251b01382e10387f89bf304345b54bbf887e041c225414b82962efa63ac4991c752f96114822f17c931c670b856b1f352f366fc8474979301fc03e8522976f149c7e343998a1a0eec1cc4b65979a2d940c28c74976b406c5da4b6196c231c40c28bc896c706145b14b5b96b62eda702c6a1079938060c181cc8def01f403d83190629178e2f18eb70ded37ee011802105b912a601084431e9a34f424243cf879e12a424242db8042090c16d8f690a42377c211817507b5375e121831b003209dc069809490332064416810d1015371e1e8851a9b7b12046e34db18aea3fb45654daf9d7234826cbc3fb1e95362e0868932996715d46594cb1916604345024b5f91520424433473386761ccc54984d70632172c6588b5e9b1314cc28e4ab5864236541aa8235156936161908d818b3636d26bfc1ff0a150d76299835c9af716642ec435d89ae0d745684caf885232ba6bcc53315a135de21484210a3514162c085330a092a260ce8195151135ce24d9084810f061c01780c5010e14a42ea4d6b891e05e26b3c5a504e931e619682d705fd120e241831698ef090c18a831301f209ac2904bd78ad615b44104b5797ae31dc5ab40f181da03c42434bd7830e2d5a5aac18703022d525e5cd950642384a5b4c5cb195a170a5accb59030a06045b44b5996b2061c63c4bb7976e2cf25b3cb6716612ee60c18bb8978b36dc0098dbe977f2d0c5e2818317ad2ede5e98183177d2d9e5db818317952d5e5b3818116ad31de0c28c769ac3149c7d14b87844a2e1a6a0c029010d049607481248407080c1244d3f8052018a180c2d7060134f60da8176988f008c0108c468247065c7598122826b04d459b4d3b81b601b269cc827104612744154d3781b610dc01b842f082e101269ac51709dd07fe0ff82991c5134ce20a85308d8710841ed44a3894605b430f86c29a630f6424244719bf211c2674cce91efd348e2368c86835306a403d80df1c65329e01580e7030203240b68ca700c534862058385075d347e073819502d93476079826a9a3706947784d1981b6133c2184d17a01239725d2c31f174910e66cf849d08711a9e29286a68fa700343e94d1587ae3d32689c1691d09343e1038cf49a1b043480e4d0985a60c0267aca571bc533b61dc8d8099d70b5c19082ec99d33e64375477d86363d8202dc05b00b21df2591c5110566149c5914137805e04da66dc13519b52d7e2e58b5e80330c6c00c4031818e00c2373c0d10dcd186606286189373165c4dc4cdf809e38b266ec1991e890d762bf835c99b7065c6354cd980e63f8266ac03b1c290afe16082bf017d046e6f0811a8a7f160429f85c0999715ac7064cc3821a3972660c047074d32f606f8e54996739bc2c24359856e0d62658c375195f0a5c7ea4cad867e0cf405f4b5f86322d7a261c1c7098532ae24d86d2995301ec03f848a81fb15842b180fc994f187c2f54ca3887e11321a5c1bb0695327610684ee98cf319c4ec4c9b99ee088c5794c99893a38ea644c2d3191109361268354992f166c48749b98b32166c4dc4c95846a3c021c6c07f07193226192830099070c844814c8185220a5c28e4c5189de314431fc04909d9084605c863e83fb07f41084c7b836203cc0954c6d803e3d3a1c6c38d00491dbe2b4876e98d703940924395872a0f6a3c3c56d0f0d31a62298fe098cf26fc190899095df2bbc69883b91a6d315e2b08b1a9883310462b4c63864a2542624c52904b52b166248ac519b2334a62fc20b1cb531764e783251361316e07b856698a7314c6b34c518a423a2c2774c4998a23122218c41b086130162b88c0484c315c41304c5793360cb44b34c539ad616ac6a44c51845608845664afd95fa34bc1128d04989f0b4c51f4c4d9366396c49d471d8ada1c724abc325064e255a625c32505fd31266788cd915c9311e16e8e408237011c08d4c45932a0cb44b04c41864e0c944ae4c3f930a26cc6ca89d08b670c9417f8e7d0b6503be07780f10acd30b62b88c2c8efb145c3be4c37986e33c41148ae498770b4c168895a9827304c5454c398cbe1664292859e986f089c1178acc986b0cb46d346e185721b82619c5bb0acd0cde19b8f10986302ac054834c985f0c9c1aa4bed97da1bea616c5770af2262258ac441162930ae2bb849f08823f042d64aff887e2bfa614c42d085602fa613c6a908952eb624b8bac930f15cc2ba8986984b04cc17b46878d0e17c2611c23504a92c562bd8b14983b2fb432a4b1582422c5260ccb9b07d52c5658a8470982b15dc220849f1f82381a546c2d11519304e7028aca981f2ffc1aa461b8cae186a399c5c709ae10a43994b15962a115a606c4210969301e6f88b16842313b40248210980b16246d185ae97ff178434042c99fce038405e82c897f716042e04bf9962a364a56ecadd0b3d2fde159854697eb1444159825097e30adc3704bef856e3fea5f6cdf708e12fae7c48de297d3382c1914be3888212646f74be1873a2b525efc2cf15592f7600f8023088d2b4e0848ad2974315b45d042b5856a0aa40514bdb8562) (ReplayFast.packedGroup 6 0x2cd40658009168a114c2088c6908be04cc34a83b307022cec112806b14a500260f88b3900360db459a80a1002a04b40048b4902ce08e459e8021001e16f40b7840b014e2cfa0b7c009169207c459c85bd00360db459a80a1002a04b4065828b017e027c594819d00e6013c74280e30bfe187c1a782fb02de11a4301437b982e294a0f8c36d166a03f4598809f16520ba40f8436d80122d2400a801b025a0a5c14580bf066703845a0428b8012119c5a4421d8a322cfa053c519069e2dbc05341f18142032c0048b4901fa2cc404f8b29033a01cc11c8b3d009e3a1400a801b025a07c42ff86050dfe13f434d837b08a62ccc5a28b43084e02fc28c8b3f070a0f342348603096a16a4269833306a62cb20f8c015003604b420480bf1682036c36240a1819600245a480fd1662027c594819d04722cf4071812d017a0a8c14e8b3916660ba417e80a109fa05bc2088469168a14ec25e400981fa2cc404f8b2903e2087459a80cb0d3e002452982e906da2ce210ec1f1017a08e459e80fd1662027c594819d01c604b4148829516662ce40f982fd05d239ec3048b45168618ec30f8b41051605ba0f8c239167a03f4598809f1652038c00a801b025a07c406080cb0c2a02fc5a08b3505d2106c20b8b39166e2d1459f835f1d4e178a0f8c0fd1662383404f8b2901fa2cc40048b3705d22ce411c8b3d082606747428073009e1814363812d06be14c41a6400984722cf4209809f165206747428073009e117c34a86050bb603f459880e319be087470a800903e22cd41d88b2f00c201a4529461584722cf404f8b2901c6005400d812d018202fc5a0841b082e2d143498b3e8a07106c26784b481fb03f45a384ff89f60dba27ec239167a027c5948073033a038c7428e4b1686114c5a28cdf0266013c302837b05fa3bb466e83511da62cb21b7c1ff0a3903f604f823902ce143407e82a1043d03f607e850286db0a545d5423d813e2ca400a801b025a3c3c0708b391d560ba459842399e1610645a040f78c2a085207ac293043d0286312837b0c9207cc174823905623bb204fc00f013e02ac0508b49052e2cd41508b31044a0dbc52940a18142027c0798b2b00e603dc07a8e8509fe2cd41498b31047a319c5298b3704522d1c1b684fd16790db65988051025a104c2ff80c916822cb41b68c41168508f60798b2b013e13fc59a829516720a4459982fd05262cc40f98e850c8a08f227fce1516621c0c52980f501ee08bc5a384ff0acd1c0e04f80ab001e0dba34fc2211c262cba050c09f017a03cc5958015003606540cf8b2d1672028434f829f1766294a298c5a90a611b5e1c28e0508bd027e04f8b39043e2cc45a08e15166a0dc61b88b36884f1024213842908462cf45a28703167d027e10f8b3100a203cc59580731d0a067c04f84a50dae102421384290846117c59e8b45167e1a84381c46d0e051b5e04f821f166203dc07a801b17e62d1c096822704522cd473a8a528d8b089452945ab8b72159a252c015003604b406080bf08cf10745a0409f81e62cac0cf8e8501c6005400d812d1692316c06080bf1682106c5a285ab1686027c36b8d32813f2d0420d8b45082e2cfc236809f0c461b140b684a5097e07142338b2c98b72d2410f8b3100a203cc010812d18b616040978e8f08262d046db8b3c9d1f2d24595819f00e63a1430280a30d8e188c31c85310b562d146bb8133033e038c00a801b025a02fc25e84bb08d212fc0ee816f165a0c940e84e8584f6007c7148b31002a2d0472ac28d169204b420e8e549cf70a342298e7a82832ce40d18b29033e2cac0798199165a04b40a0812a81b30a8c06c8e8e9c8f08847748b2e9c1b385459a4c418286391a096cb41025a294c53acb3714ea2d0a096c12d16622d0c59b8bab017602a421b80b919c61162065c0cd01962cb40508a5286df3104032412d815202e4714801106de04cc032812d14a50dbe05c8e29002202a41b78e0d00c90dbe52980a9017238a40fc8b2f04562cd41658a53166e08ac59a836d06de2cb273ece29166104b65a18133025a2d1c7798b36825b04cc05c8229166239f40968b289cfb04e45968b43017602a43038b4086df39f45a38a53019202ec05480b91c3e38a459b8b2f0022008c28084fb04562cf45a48b35082633cc59d8b411e3a338c1d3836f1b5210da73eca531d3608b40fc8b2e825b38a400f812c8c7b3994597412996820a645998293166a0a845a4804f04f63fac3638531017a02e42d485ab168a12ec002c4cf1685000e0d1804f05d200043008e4b0c7a001410e40018002000c0944e7b843a18548224c5b81ea316a70dc4531c3539d602a80d9017d39be12e82c49cd7066414085fc9caf01d414386009cab09fc1428b351d5a2cca71cc41d0b7a133c25d4391872236da719ce411f6538b62348a689c3704c459440a181422d0a70cc36d166d150e2a18b469c2b08841128b2f14a6384e7748b409c1b2d0c0ad8b369bbf08ac5974c6781b201b4620c145166d30de7c78d08982f056c7294bf389ee159a5f2cb7d0cfe2c7a5ddcd7d07722c725abcb5717752e1e6208c6694d70c6c5354b79939e2244086891c95fb305c1ef8b40875f011c08e4007800e0eba535cddf03660c4a52fc1d709c9296e5358afd14be089c52d4afd845208bc5bc4a6b97222e1c5354ac1986e))) (q (q (ReplayFast.packedGroup 6 0x186e0618d3e8c2f060468f45db8926176a146c5c90519185606a8d9680ab015466a46098ada2d42302c52717dd17e62b58aa88bc7110c62b45df8a4e2fd22edc5d1207916f66e583b50805016624080588b7303147004125833a04922a1c24f1a8114c65dd8d828a033ba46b244fd8d461b347fe8bad098113862bf8a150a12134e76184ee835f06bc33b44a58a4a1512233c4931dcd109e0b48bec87633f142c2437b8bbe162209ac56b02690dde2a0835486eb149c2ec4015883a00521b8c4ab15a10db6086844e86cb13a46d2815e868b107421b4333810a36ac12d42eb8a66146a165c2b90cfa39fa09ec121027908161238204853f0cec29984d682733294621813915990a662b58f80852f060470442958aea161a145c33b05162d3a149c13b194d0a4605384f301431bbc020826501410a362c084af1e310a2e2e5837706ea32bc2e0417782ee05f40da8484847b3c846ea40d181a2025a11cc5d11ec508b62c085c284530c8419689c4843f105c1ed421d881a3efa10bc31b04860b6c552409581da05e201fc03f012904f6082813d0c3640720fcc95712c507c629082770846413a0b6c02304920a740254033806603140c18fbd02d9078e121831b04ed06b6292876e834715b46da416f981e151a0a0c52517c104d60838f80825b01fc2108fd280b306d4606400380b2000a095c10d20b6113a094c529010a2afa07ec25301f73b6c16f40f78a56147207ac3c501c714ac28d40d985720baa065c32716f902de0dd84ba8163090c29040a787ae1482050c09301aa37aa04fc0d5012501962cc856b1725005615181ac8003000400a83331669005604f8a530456089400a8b2f03f22cc200ac0010156027c52982251cf9001626980a6800707e47194001802a000c5a0800505422d2400a85430002140459e4001800a0a845a48299166601d414f8b3904f602f400a8065167e17e459d8381000101965a48b3300ea0e14000c4130196027c529804d000204b41158b2f166e13ac59d83b907622d0c34880650c02068c5944005802a027c0028a528037050c095401596822cd40508b47002a10642808b31016210dc00d82c5013e294c1118b2f04d22cdc79182f28163005420c80b6802b02c45a08015016f006c06c4057803640dc21b4015816e2d040588b3d013e294c0718b3f0bf22cec1dc8b3d014202c45a080e3167e17e459d8381002a2d24209809f14a601341d8869106e203d41658b39165a0a44064805681eb2d04058809f14a6088c1628b2f04d2138421b40e3968202c404f8a5301c60324596843709be2d0a071c07701422d0400a8b49051a2cf4209809f14a601341b882cb058a2cdc148824b02822ccc30281f31c9902de7398b3081632cf405e80e30596028407a8b311682027c5298e19165a032420480bd016e02c40268001025a005475f84171caa2d245a28b3f033601dc30086911c363f8a07acea90b4a07fc732827681c702f416580d998162cda050c09f14a608a4116863d1661027e53a8b4080af2ccc0cc8e56802b005459a8057168d01960a4812a80af13ec59882251c8e294a00ac29701c22cdc67180151685006e2198493086d005620e83688013066c7ef40059c3e377a000c239167a002459580f901f60004209841108162d245a28b3f1682159c2dc800500ad000e70a8b30800303d45988001168a04b45a180150196000c5a08b35017a133c11e8291096a2ccc10a909901b1005604f8b29168600045a280091656005400d8065032e068c5968b3901423af45a040a189a602ac05e8ecf067a1c8a032c0f5166203dc59c8065052a3832032c0650142038c5a44065813e2ca407a8b3100ca2cdc07b8b3916860024595804f1d0a04b42ff8645042e03f459a835f1f5a0d1459982fb1d06092c16240fd844208941bd8b2e81ef027c59480f516620ba4032c06501ea2cc40008b4500122cac00a8e15166a3b145a040e3847203d42958001168a00245958015003604b403b8b3f0842120405f8a790c05019607a8001168a00245958239025a02f4032807500ee2ccc59f829d090229e425e406581ee2cd405580f51662027c5948e8501c6003c66f8133044a019452940f781ea2cc404f8b29009e3a141488b3300ea388c10a40f5843e0a4c59a80cb013e2ca414f8b39034604a206cc009165608e459e84690902185c59f40a7884236f2001c015003604b406080bf08362d02000c01f00022cc47158b3900022cc407a8b350196027c59481a5003e04a47144001813e2ca400082e900062ce2000ce15166a08e459e80d9013e2ca40d284531d0a038c30a80011c95000e0018b2d1c2a2cd411c8b3d014e036424b80091656027c5948e8501c604b459b835f1f5a0d345998ad100ea03dc064812714a503de0d28453184a38ba001ce15166a000c06cc239167a027c59480e305220a545998b3905d203dc68d4003813e2ca4001861516820ba41b88b38800708e459e8e15166a027c59484531d0a000c59c8b3706be39e2053ce15166a027c59481a504722cf42298e8501c604b414b84a5014238bc72580a702660ba45968b3906ca03740f140a79c2a2cd414b84a5013e2ca40d28239167a114c74280e31c5e392c09c813505d2294c06c8b38814301d403b821d1665002611c8b3d013e2ca40278e8500e6067407e8b3106da) (ReplayFast.packedGroup 6 0x2ec0f44c69821a0a62633c48f0b4d058622e816097b302a45ec48878b36221a631c4bb036a122a5ccc57109362e6262dc1f704b50cce29483328cff396c33f8e7e98af14946bd47098b2e1c22627c43d021a1b4e369844a988303b408b4ae7840e2b9a61ec243062913a624984e898530f6428d49a782d2269a612c2b9185d269e37d8e490dc5264e29a8537017d08a64d3895f134e08a44c94c1d8a6a414420f851a934f269c1908c6312e52bae575851a982f40ec23a413d838604f2607c5810a661712596cff7181d08f66fd823c901f159459643ff977e203a09ac43d0269025e0698096801b00341ff4b49801a2d2254fc00d153d0a2e006828a8e670034399412d801a04b260ac00d1c692da60068b68951f003454742bf801a0afa607c00d195906a600681a8871b00341c64337801a0cda606c00d18512dbe0068b6e97eb00347db4bef801a3f225edc00d1d7902fe00680be804b00340124bd5838e3cfa5dfc10d020e2072166c52505992bae6e5850a95a7149471d4a63802a1c622aacad50aaa404a516c169177e3e2c18049dd8a4a2baa1bec31d06f91f6e2998522802b00342cb89df0b3227ac3ed801513ba0f5c290824705220e941d18a9f004a05d468a4099813240b402084f28c3f003465e861f1459292e1cb8a1e93bb292c2cb89df13c6277400a85590b3a226c50f839708921abc3528d9107d60f1404280b111b9295e2478f229497277c2cb89ef1256278c2cb89df14c6043444d49df8b0214cc4d0c51b0a3a372c6bf4897801a2a7c69880249063249444b8d0d13bd1f5e2998f688fa70b1451b47af89563ec21bdc2b906f51d2e70884c28e8f172c19d85810a661702195c4911ec508b611a80f682d70cec2e5822c802b05ac2cd80151326172c2cc89a10656268c25583718a6640e2171c10d1c2e1acc32f820b05c50cae195859b0b322684841853302d50cae25f842f0b3600544c989510656125c1b8899f0ab2130436786b71bde20c41788a4286e3166c2a98b9913490cae25f842f149611746bc816a802b166c482859b133a156c00a865705c2043443c40158b3600544d1867d0d9a0cac24b84c310f10cae2cd8015134605ac19589a515260c7c1ab81c710f100562cd832b002a2692195c59b133a15642a9859d0c12162410386eb0d56295a00ac00d0b32166c4d0848f02d612ac3d7855b0afa0dc400a845b1062267c569899c861f16646d9405b861e05ea006c05b001908661dc8d0a801b1f5c3e9800d1b3e1d2c3a386ea83a7130425284970a562a0a0e7c2d704320cac176409b83a6026c0e74a5b8772332238ac715030e296a5ddc46907b50936190824d1b292c9e1688b26976b17245fd436386c6378a53cc53314f10c462b3831104050a2e18c833b16e60a2a590cb2119da361a50bc51b0a420a7410145f98bf20b842ad855d142d2d4e5a98bb497472e8c0c2818317a92e8e000818116d92d865d1818719992d4e5b0818703022d4a49ec93d167625125d9cb97030e32fa5d6c08500012eae6e5851a876f0edc6c14b938b3614946e74b4b80e62d2a5c8c56708ff11fc210839496bf05a460a4b51996a2e440c18c8a8d3f15cc34f44bd897a12d25a4c567153f11142218024897b12f42e485c095133b0c1b745b59e3a02f457840158b92069c272801509c5011602283af09e5108e05884231ed10a162cb859b137d08ee0f982850475134626880ad015216d425d4a8795122a7c0cb8a86968f133c2174b458636090c13a4b438ada04343fc43ff80fa0ffa5a0c0ab017a3eaa59fc0e11e2a107402b8eba967b02a405d84369677253424f893e967340642c24b379b32368c5454b358b2e2c1a598c19b034a30f2597c07504fa1802578c0e1086d1d767348232847f22b44548b35114608fc459875d072e378c5f586ab116a1b342608499115e2b4629990828ebb0c74448823f1132117459a88a30b4a168c2798ef904d20ae4203840515a2372c79e8af0847f0c74448831b110a2cc4454823f115e22b459a88a310ce0c6c442875d06461aa46d08e49165e3c0445a82351b111d7618e889110ce0c6c44282d3072e13cc15c82071df508fe59a88a30eba1d843d485a506360f4c13383d7014e3724120823f004a30a422281711a292cd645488ad063622142cd88670ada149438086b1178e2262599c5250df52cc61908874965f15dc2d78e070a56127c84188ae965b08f42854b2b8b32166c4844b2999023c72133c26704de13cc7d08520964f15d4593455f8ad2157a570c55720cd269e63189a695a3369469b4abf81ae38da554c50d189d2a966728d2d0442340252bca57089129d621183da94a7221c17249c58a6e146a4d9c169183a3972238c169087e11c41804887921e221c08689b2932321dc08689849317039409149639bc20eba3c1c78316be041c08289388f0720fc409810d10511c8e641890e8e07031404546ff86420c0232cc1c7021a1962377c7830c591b4e80082e28d8f05dc24544558882127c22a46c5865a1b4a34fc5750ae2262a34acc2d0af62642349c5890de21a5c28783be8b7306542dc46778a4e2f6a00ac0df00290a4e0ca82928c9306ec71c44a98aee2b821e9c3d30951191618d8c768c7b08947ee463b881641f21a2c0e1068918960a88e3e8c3f038478b401b8356006a1e7c48f079d)) (q (ReplayFast.packedGroup 6 0xe5c355851106c90b6628884f31bc22e3c1cb80b30ba20b641f5831d00862df416e81f11522123611a89b90aea161437585870d5619ac32b8525091a343419188a0891b27d463c89a887d714442ba85850dd61aac27784f3072e13fc1b2c0d706c90b662ba80b307d60c745be80b3063a13cc0f884ef01c6010c59585110aea1614375866b09de13fc38c852505b10fae27983970a22161437584ef09fe09cc1b2caeb02f509461e182510456089466b42d9846a090c53c890718f224d2139c5250a4e22e212fc525126107763b789910abd05ee35586990ad21a8c3b78559089223ac45583eb13e9035e46f85250a4e21441b688b8816713bc27980d7074602cc3d48ff702f603e61eb9083014e09040128a9f1e9a03e45f9417b8b0613cc27780b305b213fc1798397040a0d1c604817b19660d920bdc4f303ba097c0bd42058636090c0f841f987ae420c0538241004a2a7c7a68f7101f216aa0f5c4b1017d07760ee836481af035c2c180b3114a13cc0218347072e13bc7fb85110d3e0bcc27f85850dd61aac0fc8d4b08ba07ac01e836483f3274c6f181f883d737845c783a7153e2d620eec0371e6209ca06bc8a509e602cc0218583068e0e5c2778b8f1bc20b740f584f705e6146c60484b71a91010e6eb804303c502ce279839709de160c17984ff058a035c57580b307460e9484184f703ba0d1c604817a83bb3fdc5b78205169102ce27984ef1bc2258c5c7902d09fe035c57582c50b060bcc7fb8511158a2a94797803d00ce02ac54f838d1a82275c27b8311091a122c5ab80b3109e319c5f8871882f7338467b82211a49035e27784ff0b060bcc162851109e60e5c0ee88a5158a3cbc06b8da500d638f41d283a3154a054422e858b0dea1a1461880a9092637246e5860309ce168c0bd858b0dd61aac3768569188a314c2c586eb0d5623bc624417b8b0613dc28c8a8f02f630245ab8da71125229627782d989fe2baa0eec4ef058a13fc2c182f303ba117455241dd8b0613bc27f80e314f213cc81682c505e614442c586f10bc22b140358f2f015202b40ee904d12c6378428d81790a562d5c25288a516462142102c2d90409326e66e86a281c713e46dc851a8167125c23c80e30165081627784ff0409319e452852910b12df62e88c66912721645be889291df0d8c2aa852711dd297e4f9808511d10d9664d8ce083af075c52f81b906c932b66568f1c8477390c11d4cb9857232e2575c5810a662baa29dc527076114e629d8539017d074e36686df03a5237e293852511bd14fe2e5833d0a7d32e615988d4996f0c147a88c77846a30a61e2852085db08841764a838b0214cc54182ea896b172c2c0853305d60dc42e08421067e12d2541ca831bb52fc615c8a36909f177c427415982b2056c38a426387ae098a1d8c2b307612a0e23c8a829723149c29288e0957714cc4eb4a918b020dc45c882ea905f149c5f84561981a37220f5c1eb09e5121e4fe8a011a2628121a5c3a509e50a6e2b0829b06950c8641b8321105d07ae72081ea86972a441a5848693af147403e8c2900490a6e151829b0a3907264eb8abb039222ca622c5d90aaa311255dc83913ae224252dcabb14b63312632c52b21050d36042833086270c4c1a68c61862606cc18b4c0993a607e41b18b8696b730244094a5598ee29524dbca9f090d255e5588b5b196d05b60b683d483f326dc0fc832d12ae265a2f3c5970bcd312629388ea988b165c2cc8a02876f36341db8d7c93a7274c6228325064e2552608c5211a4e146a4ebc1c30382275a604c847038e20e25dec50f0e312d6e1dc8cb896b30f6466a43d587aa148258ecc551a920ba467f4b05810a3122111c22314dd045608a8e99163929ce6b88b05077235d238ac71514e52d4e5ad8a6f07722d640008b5303062ef25e9cc0907723042589c41116252d4e5e883b917a52c766be8b1d077a3632111cb5304462d5254ccc6118ca2a626a0c4f3071a148269fcdcb1a5313e428d4d27853a0922688ce6d1c560de2572c4eb0a612b5e6948d2707722b9210ccad70432344269bc02b00520002590c0c903a10e661cc8b2098cb0ee46324d3381c23ca2676cced1ad12bde6ac8d5115ed0b1e217853080af015c163445188a2354a698c51720511776090898e837706ec72780b688a32be41dc8d5a870f014c1c384510bb934b62c28d1f8dd6195c58b4d1b806e2b32685c3211cbd32ce01b8f3104f1322e19086ff030232ca641c23518f131d658b885898e7089469243eb810a0faa5dfcc8b12991a56294839d0aa90ffe5df83ff10b9150e2b9869488ab15dc22a44a38186150a02dc1b300b50f4e24883d2884f166c21341f183e214720cfc59918e903a60cf80e88343068425144e18a2e13825f7c0cd1cd52dce2cd8dce87cf14a41f34a8f96e62a3a407c561101d2d9e2318d6c86873034273434186860d045f74a23821a288c6fc4b6383be05920b1c43d18d103ae0b280eb02c52d565b38b5516c631ca37ccc8304e10e661cc86f9162533b657b83bb1ab12ae606a8ab899cb15c42d7455599ba1552671c1190001337e49d8aa3130933762ac844899ab123c3634ccd953e05c47a64cc9874613b265ec2bf03c20c741bc4cb58a120e2c58d4caf953e1212656c0ab1e25329e12e85209917242c192891a99072ae413a4c77815a) (ReplayFast.packedGroup 6 0xaa467785191c76002467e419583360664681864919ed016667d85ef0c7202940458d0701b62b3402680df194a03545bd80e119e2030405481950816264467e84cf0c92016467b8c8706a639620cac5e900e22fbc67b86491a06001c621813f1c1d029606d8acd01be329405480a48117036c56680d516f600a406f8ca501822d241278d03081e40ac0458063026604e409d8e9117cd022e2078cfb0826093c68180e119e20a0c06d8acd009a03545bd807101be329406085e9011617f40ca8c86881f34041278d03169233e40708cf101aa2dec05680a91baa140c6e5837f08d233f420783df07921a842fd82b31e85093e06f8ca5033603545bd80db159a10540708cf105062d2467c804d0e0a17b4054824f20562b146db8dcb19fa3d041258de8849f2b34652861b014b04cc597408b8bd617cc2f48b4919f20384678828301b62b3402680d516f600a403880df194a03040528bef0bfa33dc0cb8c4301e6022c1ef8d1d19f9022e045824f16973f6467740a5815202ac0528413081e33ec67e9043090230346ee4b4981c233c406d8acd158a2cde275863c965f04e409d8e0f17cd2cae2958ac6955737a4636844694c713bc1eb8a6292470d545ff8548874b2aac14880a7048e0e9432248958522029c1208f91074a2a7a41dc57f08c50ffe1ff883b112a041449144bd97ea003425e4b23998619546fb8e491ea231dc7af4b1b8a4e2c5e2fc8a5916852c0e2ac855b20090c4e293831295eb31942d745f98ad617e20c8c105203e070c0c8448d8a4e1232574cc070cd9123658b820b0cb6193c2464a81846a30a423a4a15973e19b24f3c59716051fd60648eee8b2715fc2c9468d8d1a21d21f0c7f512550ad659b8541185d08de24e8e1d095108262fb83e1081a01dc06286190146072c1048237056a36b24f2c38307be08744d0c6870111267e0c18b9692db16f445f49259ed63dca46cc3970521222618f84708b2b167c574858687ab2a0472e43378f520c6c12183d516de0cdc44442058afe1652021c24309e6081405380428543145c2bf8b1b1c3e02f41508dd514290dae19d831906d520c641888d90a4e25b400a8ba1124914ee288853a906325b44cf851713ca366437586571061267e4b6899f09de13b464e8207124a2a8c4f2857f1d8232d24cfc925133e23644b68d1f158e27946cc896c933f2b1c4f2851d1ed208d44cf896d134236642c086eb13ce19ac63c4aeb85722c02563cbab14292a964f789c3064a2692548c20f041a0092395c0e50e552a3e02980770816180253cc89d045a36b2535c2350a4119fe15c867e94c714844e28fcc8627082c5b942a38636224c7b482430f520f545478b6f05463e3453583131b3a30ca52ec20716e520be2938dad105e1fe61039010847b08f46ea468d821a260a05dc56d0ff1015e05d80a90172015c78e460f818e2cba186c0ef1ced07fe0ff850682ff0c340bf40078c1e1a342298411000e07d24facbdd1b991f6e3ed8dcb14f127c605e8ea2935b2b1c1ed49a9809a014c57a49a78b423fba4c8ccfb0822340a2cac5170b2924d629a851c925b2e8c63f8ba316ba2f0a483c59b0a4a13f247bcc9d004a083c27748ef841a13ca471c4911529237e1eb8c50918b2ee400048a58a4e22fa363c49107ae1b1a450c529013d22762938ff317ed09961328404832337cc0c845bd91d2043442b4427892e109a28fc169128d101e5e98a7e87a315dc24f85e6813f165c64c40418082027a1e7cdcb0b7a10121a0c9930a39078e01b8e3701b6101a091c49319520f3c05f409185d2048a03cc31b0486078c048808f07aa01e45b78a8f18c20d0429c83d10a3d1c1e0b487068627090c18948978ba20c646d4489387ae02c219bc2430efa108c7d78336910326b468688809113090c7b485370625221e54184b4844308846f2486d8b2e1762057c00f015d21462cd89a6909f16645f647af814a32f2057c0af1999191603f8896833b06745a54033832a00ca1b5c2430c8a0daa301c1db06f116ae2998bb48abf15d44c245558a563da2246c2b304b50fae6fd8ac687330e640ad8d6880ff01ec03f848886930e741a443bf8a4a238a1c3c38d195d0d9625280f507c50d262b482dd0dd616142a98b8c85bb1aac64d42d98a4a27c20b2c10d1111047608e816484bf03bc022425181c629e20eec2d70609073e1a481ad845a31e20bdc10d206a29742c240d78a4e149446240b3839e02cc288858b0de21a5c06b86eb0d5613cc1cb82dd008605ec29287190aaa166c4aa40d7885e13cc1cb84ef09fe144447b88f50a4a0942059c1ad09e6097c0e783970166144406b831d00862df44dc81dd0a4a05ee4ba886d0256254a06bc58b0dd61aac06b817a835b13cc12f81cf0a2223dc0d6890284bf0a34299858105d61ebc82641cf81660b641f581cf0aea14442c284f300861bcc36486eb0d5619ac32b839704be2a0c1b285750b0a1bac32b901d0b0e1dbc44343658a4a40741b28de31a1a227a1b2c9f113ea26a444e86e30302131a12fc4f300860c741cb8511092a07c46ed848c839f0b6427983eb008610bc28885750b0a1bc434b84ef072e13fc0e7851104a2298a0e7c5750b0a1bcc36486e90cc21bc434b86eb0d56097c292892d10be1e044908907098e0efc2608449039e07140df8411070d0b7627784ff09e6))))) (q (q (q (ReplayFast.packedGroup 6 0x40ac2218db6810f340402b84d909ba002c0038be700f633e40028cfd007a10340cd8077014a00c407280b51c5e2dec2298cfb1b6e0084009839300fb05dc7bc809280af3404005800519fa01ec67c8383000e2f9c01a803d081a066c03b8031085e10dc1ee841919f6014c02786010bfe184c34585f3073e17548158b7b003b033c02b80ee802f1f3430b400b8062002c00b8acd00362f1467d401b803600f200bc05d00f633e40028017077a40ac6948d04802f01ec02e827b000e2f9c67c803d037a00c403e8cfb083236dc00e80bf002e05741ff407d814a02740028cfd081a33ca00bc00519fa06c4691808a801702740038be700f633e401a800519fa02940058c43002e2b3403e8cfb2056025203ec27b006210646db8831003a0ef40db8d0519ee13e41478d06802f002c621807d19e234040a3801680fb00c4140827d050633dc6778d0700fa3b92005c00519fa001c5f38cdb01862b3400580868187374c2f786130c6e027413d800717ce01ec67c8035007a066c052803100ba018c8158419086e12fc06381d080f700f40cd800717ce0294061807b1886037c66d86130c6e038413d809d01a9038601e807b1886037c0038be701ca001467e840d033601dc0528e2f0cf203246788f311599037e22980e080f7369406f8c871c5a0ed467d8da501be321c03d800519fa369456680c9009a030c01e840d033601dc05287f50bfe12fc34d863b07ba10ba03dc0f3036201ec018827b017e1074683828f05122d2c67b40df959a03240038be7009a030c0028cfd007a10340cd8077014a11b430b86230c3a028c319827b01ab072c063c351055a3c7467840c3800e2f9c0c3861516f502d61ef82e6807b00f46804087806e2dea01ec03d1a05013e06280c91a362dea01ec03119fe106c21b84cf19fd00ce63184b2800b372c01e8b7b000a32940038be7030e33fc0438cf9006a340405280df07ba00cc566902b027500f601e83f119fd00f606f8cfe805b02d4566401b805a0352002cd01006200145bd8cff082e0fc401e4005810e340467f801b000a372c8154005800e34040438be7000a321c0c28cff00362b3467c8035014a04ec1ee804e8037055c69d400580e234040038be7014a006c62180e5000a340c0d28cff035209ec6e58cfb1322114c71780c3018e2b346788157002d021e0438cfe803703cc00d408b800e2f9c0d581b10116329204acdaf00c5021e1f680de809f00c467f8d01082e00f626f84348017065c0038be701ca013c0c380c5005e01dc0528031146228cc66d80870c22184c6e984bf0be6182c31b85d502220f741ef8cf9007a0e9c218837f1a060824005403387ba0f141f683f1012a33e45bd85f50bee17cc03880c50c2618e40198c87072203b2019c00717ce029407385b900662d340928c43028e34ea076c0ed036a120428140ef99b6310a076ccfb00a6001c5f380a50062340c4c8819b00ae17fc635827b188606c460a40df882e00c42194095800e2f9c1ee83f10baa2dea02cc469096d015e229802d01bd011e07281f4805b114c02c8d008053051c78640079a0203bc003802d005233e41c58cc109260f3a014c047006203bc3128acd005a2dec01480c300e2013400384bf014a33fc26f84cf08323294681819b01da33f4206838307be03c4643807b022e2c8404a86a10bf6015c22f409586a233f41e48469012a06cc67b8353042233c208bc0c3005203c4643807b07be066c02680310c6a18cc2f98fdf00af1c0c13d82a7017e015c67840f183062792076cdcb000d011e67f824b006203bc3128acd005a2dec0148007097e029426f84d9099e13746528d0303361c5c7bc8183190e372c6db80ed072605da016c03101de18945668b11005a334c67f845904da08ac678402d81de00c4588826f08b233fa003ccff19f600c4077862509be133c6528d03000e33e4016813f1886114c09c8962805b18545bd804701de133c68184df194a1364052811b1882045c1f68c8701e233f40c1846d1021001e07784df194a133c68180310c4a2b340648cfb014a0ee401680630bd2001c621813f1ccd04ee30d80c31d1103be68080ef029a3292077c0311a02189456680c901de33e401680a51b86046409f8c4319fe36dc67d902b0702018c41885eb08a61a24681843107ba0e8209cc3fb16f60fb467e840b070a0ecc56680c300520f74023868f0be602240c18725190d03be1d780ef0afe2aba052cd01014a3294018813319fe137c59e81e481c30ed467d40df98f6310a052c0a5159a04cc06ac03100d9029602e81bd02762f9c771813881170a4c6434031806233fa043c1870c82336a02cc147188500c606080e101aa036c6788b7b159a00a405280310456018c6698059166e40aa02cc08b1a0e038467880db159a13e431e40318116341c06d8acd01be329406a8b7b01c233c42f485eb0bda17cc02c8087039a00c41da819480632b34026807119f640ac4c883bb17de183c6828cf719de13ac66980311d960f740c18de11fb2321a0e6cacd1a02133c0e68cfb20560eec682842f07ba00c42758cd2839b0fe40caccf909f20ef46824087832a340202ccd01014a022c68380db159a037c65280d516f6038467880c1032a021c5f3805909f22b02043c5ef0c7217ac2f985e9009a28c451981870c32021c0e681cb0946) (q (ReplayFast.packedGroup 6 0x1ac5e588fe802f246c001878f129a23fc2bc82b9184a005c33e852b0cd60cdc28e8c8300d5000e001802306ba252a001c9270a2622f40f2891b056e008c4a58517129a165c2bf878f183a13bc27682c518da07f46f48a3b0006141c295889c83cb07940118d3112950796011894b0b9e15fc83780231296018e2c8857f183a018a0f0c59906e9015e2c286eb0de219342f08d8f045a19da011c8ff00ae008c288894d0ae222f429384f3040e366415983b10dd614ac3268c230a39015e288800711fe362411a88bd0a4e078414a82070b3202cc5688944800f14cc2c0800700ad078647f85751236363c587858480470e5c4a6801d19d224fa010c94d0ae2249c28a85850dd2368437885e111fe004c010802303c224c4252852b1ed2275c035894516761b120f0c94d11fe1e3c6648337009613fc03584f909ee30d20eccaed003907361e981f8836f149c380412d825a0baa0d5c07d0085028605388df09d602820d4ccc911ed06563ae8e5a80d700744d1806b1376143c485817b110501ae28b81950a2e06ac0d489a3106a01840db84f100d62b220dbc9a3106a018428b857f03560074729830d150a042448541b1887a28f20d5c513134506a6485801d11060434103801d09e60e5c61d8ae2834b0ae41194195830a0d744cc895b137a242c56d8aea830b0bc4698414d895617241b841439a6e29fc01ac02f006a298209cc74f0899013e5fc8be2809b013c1ae8139103a01340278bd70b9620a46cd86f30dda1b240a188250b320dd440a8ddb0926209c260849706e1050e0278ad1027101360278139103601344148821103a366c37a86850dd61aec355880905d62b441e288251ea240340c08f3e827304e440f88210a2214941a4881c8277172c82e40f385723602027c04d1052144441588290ae2013c40f85250b2e161a027c82b104615dc026882901e6161437586ab1042378c1cb8bd70dda165c1ba881508c6207409d849309e6078c81b82f9009e04fe69f84508277208c2bb85a91a72209c40e8667027320a4026c81d009a207c09c835d105504e62928821104610f42cb8be0825f2cac11b41258a2e164a08dc5990d45045e2498f788223320476340f38a1e2072078ca5f010a362a077c8bf11d225b42fc40ed821a17e2070c39d1061037e31f84ee81ab324c4cf8cbe819f01a457240cd8d1a2402064c5731671031e5ca8c91030a3002061c169164502d66398af2814b07840ec853f051a02fa04ec56b013d02561038c4e81271e0c671408b820e041447c40878d7a19b465b40578b9614cc29f83710b02015a03ec0b1041a083c16d83d9004901ee38584c280c713b477a84e080af36246bb84b9101e080a027c51516cd01261858488803b0074024804d9a6a145c66482a08093007401eca1f1a6a13840248e988053081c69a401d940a1444502801d0166081c4c08db1126d00765028981003a239c49b8029140e15d43f58511114e161437586e91b6219ac6d08207008622544d789ff006305a43714029940a26042ba801d11ce24dc01889af0052229c2888db11842161410386eb0cd6322c4e6831d1bb612444ff81691ebe08d413b83f70a4100a616c8028806324dc4c08a050062081c5514031803a010c4734029803a239c3eb8a05130240544d7401d930200a400e8511140900761ae8a070b2e0072014c981126e00b401489cd0b2e166c50389af00620a7c5024031805227342cb8a070b96166c4d7859913fe24dc4c08db1040e0cac059402d8a4e2e82014c527056200a41a88981049624dc17987d3174100a60148597140e156c01684d7063e2f9449b402d8b2e14cc5034029930200762938ba1126d006e293856d041629e200bc3270e25002e24980b28013160410040078b960c22002ccff000a002465280310c0e3402002c005083233fa002c009194a00140d58d01028604ba002c00717ce002c62180e5000a33f467d83850816029467f80171a0607d41e58610802f00246e08ca4801733fc1ee8009194a3c7c680400999fe3404005807b19f200f40cd800519fa001c5f380a5005a005c00d8b7b018a0f7c2ea80930bea17c42f984990c26002402b8cdb009a33ec6218acd083206c4014401b805a3404005807b007a066c0028cfd000e2f9c0318cfb009e2a3c00d8613003a40aa031c02d00fa340200dc00b000e2f9c03d8cf9006a00f40cd800519fa02940278a8f0d2217b400d4017805a005c680800b000a33f403d8cf90706001c5f38035007a10340cd80a5010e2dec03e8cfb009e2a3c02b86910bda1a6c1e4839d0037018c690801b159901f6002803100f9021e1c183df0baa1a1c1e4407d9b6e0e4c009802108323f441fe83690b4601f202bc00b000a33f401e840d033601dc029804f0bfd00b600b800519fa01ec67c8383007a001c5f38c8708da185c31386a1043a0f741ef839d16f60a4c0164017800e2f9c03d8cf9006a00f40028cfd014a015c64380e7030211b400b811280af340403d8cf9007a066c0028cfd000e2f9c0528057097e024c5bd8087019203345668cf108b209b471e4087814a001c5f3800519fa00f40cd807b19f2015c25f809316f634040438c43019e022a049c3df03ed022e68084d90016001c5f3807b19f200d40028cfd007a10340cd849700ee0294566804d0c0217b45348063090a) (ReplayFast.packedGroup 6 0x1dc23a80170d8219cc232806b01c21e9c2be8733169e0bc424b8b150e6d038640287f300e601dc23b86bd0d5a00745258de2810701cc03880830316064407080170fe61f5400e811f09221d643f18f731bfa2f1a070c19101c2047c24887510ec61d343aa82050e91038608f8491038615b407087ef0fba1f9c45081ab0ed903860398071021a3dcc31686ad089e385c07087de83871e5c3c287810f1208143bf419183221eec2cb81c30f661de403980710e361d0a0e1c5270a4a1da447187b08323070c1458191002d0a2e039807100ea119433786710d4a18bc7b98f5d0e3a149c17c41c3803a0644232866f0d4a3d7415387dc83231e5c3c4803f0e7d062e3af87930106201c2cb807300e2062c0c8871b0fd90646293877483171fb403980711ee618a472484650f72050644981aa81070b74041808a816f3dcc3f6408b8fee1d7c3c9807300e21fb40868a9b1ee5020e2be808b01061d9447187770f0202dc3bc828b02820bc402640b780e601dc038807505ae0c1433786a51ef9020e2e5857d016e0bc414590270f0a1de4286856b0b36020a05bc73f00e601c403a804d03860634314862f1c9205043bc83050aa202da0a0c73f0afa2d3c3bb84970f0a191c3c4408b8afa01cc03b814103220b9c0c581190f322d3c08f808b08f611e45e0418b82820c24173807300e21194338862f1ee6062c39842e7861204cc19582e708ca0b4c50a42e780e601c41734191861201cc038819106560cbc574846505cf1ecc0868f731bfa0b9a197c72d15d21192195c57d00e601dc1458b4f023e0bc423d847902321cc40868bc0861301c4246874085f31d34471873a828315f417c873b11c61d043a6875106121c9c178875505161d2421e87430b360502184c3090e862a347018464861315f45a784971bea1d5217cc07300e20c240c782f90c590c262b6857d0b96041408687310eda0bc4471828b204e1f743d9850d120d0be63568df1203a0b842ae844b0f3d0b9e2be82f105161ecc70b87b485bb01cc03880170eb200740868f7315361fca16cc4911bb50ab628f890c845f147453a852083f31e0c5e741c983922d6a0adc15b16ad071660c8de2837f30b42a18a0e8373173c092408b9032022c437810910b506de71b84f2835f0acc582419da0422d8c71880370295060e2b486a30dd616140fc88fa825f166c16640b78b3606da041c52709f9014e72d806a807f12742cb812f15a604bc1ee8525007e14bc29684bf0b52060c25986fd08d2020c0e181c5037e014c05b84bb148a06d40dc832d145606745134053884210945248a4700ee014c36b40838b5212fc0c184b308d204bc1ee86fd0a9e149401f852f0a5a15dc24e84c5145e1b3436786cb1d9a06bc31586990d6e3684210842502663d7470386c51492291c1978053070a0f3434e86a10c26117c0418e2708ad060e09783dd097e12742178a4c807f12742bb85a9097e12a42f386dd0e1e1c442f086c90a92131401f8a51149a107421a80db045e286201fc6fd17b2293c21484bb036a28ac0c08183144a00fc510412f825e10e424e84bf046e130429586cd0d76344c56386bb0cae420c4a38cc3090d0a9e47182a6855334240c08e5c825f04bc21c849d09821b3432b8933198627ca13ec2a10a2e09f2153c51714c509f6276839709de081c406827d10650a8e6f88ab6854320dc0268833157a2032041c083038a063214fc337052b09bc15142938ada068c5b9859f054a081c3398c9504e100f601e8d34851f0cb45c041d98b2e176433281d913cd0a261528e7e850316647fe427d8ea60132137c5cb06d506ae7fb81aa84db13ec2694205873a2faa0d9c52907d100d62e88204805700ac01a40af803e02ba0bfc1b302fd056629a8dc682a7054c0ac425187320eda127c56b05b9087603f8386841f094428242098a4e3dd2102c0a90f5d080e086843f02d226cc5d28c36831704140c542018a4e2ef20fec51d046a363a0fcc5690b2900f628b82a1199200f20fbc9ef11362af44f141f592e607d428b886b0a1a25c473186eb0cae1aac0fb820709e60e5c38f896a83ef21ac0fe82e483eb07e44b581f512e61e7400a886b021a07dc46184ef066e081c4a882e5018619544b78da111c622544b841f583f225ac00a895f03ea21ac0868b430bf2081c1cb84f483f321ac0fc81fd821a25aa0fcc9690a4a00542b685d91be22b6c17241f78ada0dd41058a1283eb25cc3ce8527118613bc19b82070cfe25420ecc2d104422cd2010c17b0039005e00b8003110e07d44a688ff0af2005c0018021152a0764387831d1ed2090c058852b0b5e16b418f831508fa24f20fac94d11fe15e40ec870f0cde01ac19681ad0b5d07660ec8021929623fc001878f0a223664375866b03ea1f5c02180b108460cdc03e802107b507d600b800303ea221c4a641f580d6073c47f41d983b20d7447f894d002e000c00e886511c625142e7878f066e081403582f1065a28b402641d99262249c28989270a4a17843528365073a007200bc0171262149448d81d900d6166c0fa8d89046a07dc4a585690b3e19cc6ca88fe83ef0d740fac1d9177e01ac2cd80171262149448d8ccb003907960b48bcd1f290766001891b002e24c429287d7129a165c47f802303b21c32011c5551515005e00b891b00060ae46c487d7046a))) (q (ReplayFast.packedGroup 6 0xa4045818904de013e335807300ea013c3bb81dd0ef1062604586eb0dd2368434c806f031214ac0c587770f2e0a3c3bc829f1eba1e020c5c08b0dd6013c32b806f053e010c03e8207164a085a027c66b08ca18ac0398071009d062604586eb0cd6062c375866b08ca18ac039807103123dcc7b487b2831701cc03a87770f2e3da4183877883133da43a140cb81961d9a045c0730dd618ac038808b01c31d943b68f730e75032e56587648117149c375864d1ef5013e3a18f730f6500a63bd879b004601cc0388f770c5a1efc7b98744804700a4027877b0f36008c3b58071091900a601180290eca0384011802901161dc47ac862f0d062f52045c02901c2008c039807101161ca40e08105031218bc3418f3e8117022c2e6845b024a022a041c62f0d063a02014c08b0052020c07082b100e201d412986510c5e3d6432786810c9637dc0398077002e1ddc0658797029a047e3c58f510f09020e2b682b700e201d404140fd8cd239fa070c023009e01c403a873b0e8a1d442b5873f01c2082c041c0fd0ab6020a070c04f0e8a008c158873a816f082c07e4023804602dc027807300ee01c4070878b0ef61cfc00b8785087e071c60b40e181c2008c05b804f03161fa400e87bf023e1ae47ac418b80e601c47b98a9d0c5a1e946f88d0c81c302dc03980770eae1d447a886bd1be20bc2011c07300ee008c31686291be237dc07080b70eae1e2c3f4810d203a1e92011c0b700e601c40c580230eae1e2c7b987e88317013c03980710e8a0a2c3bd402380e601dc011873f0ea21d047a886bd0d8237c43398acb08ca081c0218742804701cc03b802301c33d4423a84410fcd008e35e86c11be219cc01187850f3e2b2c232820700861eca011c6c10ce637dc2cc802300e601c403a856b1ee61ddc6ca87790636119c5998780804702dc039807700e2008c40087630fde3d44360863105b9008e070818b004602dc00e87fd00e601dc0388f510d8218c47b980168317008c05b804f00e601dc038818b0f9206447a886c10c623dcc3bd4191809e1efa0c5c023016e0e240c882050fce0644102807300ee01d42b58f51087e1b046fb81e50c62062c59981c28323022c2e680b700e601c43f4819109261f84292871b0f15064605b8f790f6e1e2c0868190840b01cc03b84770d7e1c4424f844100ea079426d8c2b0a563da43cc41c3811601cc038877303863dcc3c041c381161dcc3ee418b86361ed2011c18b0d7e008a0c5c0b703161d5a011c741009e1d143388711004608220c5c07300ee11dc3aa40e1816e013c07087450ec61d5c0c5874081c3013c05b807300ee01c407088010f9e071c60b84410ff5038605b807300ee03847ac86291bee3e143c587e9021a2acc3d240e1816e013c039807700e21dec3e48f850d8218c414540b781c202dc3cb80b70116013c0a6873f0ef6005c7ac81c70c5e1a0c7b682ca816f013c03980710386081405b87bf1ee6043437740b783860a9c04582f90b8e081405b804f00e601dc7ac81c70c5a18bc6f88683159634341ad8357040e0a9418f8a930f660c6c7bc827908f611e43738c7c854f0be40a68205038601cc03883030cba18bc1534303829a343400e42f9840a070c070804f0f9e0c0c17c880486073d643168df11a1a1fba102c0e1040a013c3e781c305f220147ac862d0fde1ab40868e170ff50be605b80e10f760c6c52b808a840b05343d381c3009e1e6c3cf8f59021a18b43568e170f45070e07087630116171c05b874300ee01c43a88f7909221d343aa8749178e0e740e140b7816e1cfc102875085e31d045658755040e1ab467a420588ca19b4356807300ea1f446878754816f08140398071016e053400b82f1003902de070807300e21fbc05b86710c5e0b767b98796816f038405b420581c20814045807300ea3d643148e4908ca0c0c18f879705973d6431886d51526125c2614205809e01cc03882cb0e89038602782dd01c21d1410288930f5a00fc3e2420581c2013c2cb87bd1eba1494352820485e3249423242e783561ec216ec08b009e01cc03880e10e8a1f2c2e6848f1ef21eb4165c77b08ca19c4317828b9ee61efa070c141009e0a2c3a187b50ef215dc165832701c10b2e2cb807300e20b2c3d885250e361eca165c07300e21ecc7b986291b422bd2153cf7300390a2e03980751f2a19ac1654209809e01cc03a87431f2a1d12102cfa50ef5062e193807300ee3e147308caa820f01d4326820881c31e6c1928798816f11943cb408380e201d410485271b55013e02780830372116c0398071016e1e14398875107de1e7a05bc1b908b602dc39f81b908b602dc39381b908b602dc07086b30cbe2a343a040e18212385c3aa40b7816e18b46f886ad01c2043439040e1809a40943c440b780e601c47b9818f020e0132041c7930ebe01cc038808306321ee423286710c5e02da041c75f009e01cc03b807116fa1ffc3f68f510d723dca027c07300ee01c404180e1009e1ffc3f68f510d8218c43c98f730ebd013e0c2818b040a1cc410280770fce013c3cf4205840a013403b8789009e1dda102c07700e63d4435e86ad1f06403c08687268317062c3f841c397360f920c8cf8f08c9062e0c287350f161fa482a86b30cbe2a343d2411f80e601dc7a88d930fcd038604188030ffa1fcc220806f00e6) (q (ReplayFast.packedGroup 6 0x79e494856d002a079c4f787d7134a08244ed820f8a4a2974027420983ce27bc3eb89a50b9624a444c82d913d2160410189e083cf16a444c89290ada20c40f38577007e26940e885550bcd078666189e083a31f64292829f13b504f600a8ba912e1035e55180d70c1104ee27187a109cd04be4bf81e1118d04b632b86ab089229645654121821a309a004c009027501962cc849900ca0a5c63840e98ac61df42dd8f68814b0a7c03740398a4a03a2004c5cb0b0214fc1b885330b820cec05280ad0072002411e8a9680130bac23f8008807302940ed800b0072006a052c5cb06e214fc09640398b02172c29985c106c20cec5e483710a7e2f6c0528497037a002c01c801712662434292859b1482382201cc039027a27da01cc133037a149476c803918aa04842ee4039936a00e445641218ada0484097895c824315b409082cc827b25e44fc813d114504860908a288017172c0038ddb0442002c26683708017001c6ed82210016083474385cb063a0824688820e8147028c0e84221841212d208ec03700d2359a075c0eb023907ae63689f51556408a0b5c01119d900d6146853f067605ac37b803503d5085e146853f0b0210b460684b116d108562c1845c819314340648215155221f443f8879073a0d8a10ac85d10c2218c1ce8a7c819321ec44f80c910bd08265418006840b092400f86c683fb2b2c72d895283f3316c05d41f59bd213ba03fc07f136d079e418849d13dd079672d8a5283bb07d447a41c984863e7c29041c3847608520e0c32705a21a1432f85e506aa088456541b7836e274401e89cf12c215d44e0850f0b0a1ba46d087c1038224546d882070166010c44a899513a6222c38389ca83832454468803d139e25842ba89c10a1e34b20dbc03d139e25842ba89c10a1e161437486610dd619ac32b891505a206dc18f8b7f04261f6c11a8f01132a1f5c58f88d0836f14cc2c085c50b56125c333801c835f2dac2ae8298814718e405141ab869602ca0c8c45d058d062e57b845908a1062629383be830b00544f0892913b604342928ba903e9008e0118eee82af008c71241398046174a051c023014504de01185d6824b323c64683b91541047e25784bc820f39246fb816915023d7a07dc8ed0a4e0adc2b686e50bc21534289883081eb149c30286e5009e14ac327820703f903a62ec82a3009d039e10581ae81b7036c6d281b681c30acc6b04063840e1614375865700c502de15b882e80db03ec6c740639cb636c44ac404791922154593810d11c900e60828a7a804f27ac0138a110a2a2524501817b1161009e4a48027108a280c0848a0d087a34d41038a1f072e04e2013c18513aa009c15c845b0a26145c0318ac71a5e0d146b44027804e173409240278372275428982b9004e145c6a140278a2606e42da85171b19004e29381c715b9004600880db1ad100460118037172e01b46df8e37026600e46738c03002235bc0098d5f0822011c2fa86371ada051c0ab8c59166232fc5d980e508a6031409b8619039638bc697824b06a209ec16140139b7e004c05b8dd4802301b401b8dbf0072004460180e1176500466df801301ea00446ea8d5e802336fc7978d57004e003c0368037172e0e040708cbf018a004464981b502f209ac2348d6308160f7c4d083c88023008c01b8b9700da36fc0088f2f1aae00e46018d6901c232fc06283811c6e339c013813301ce35b40a38d1918b20f7404485f101d23f946a68e2b000903d620d8d6881c3055c6b640478266184c6b68147008e316205bc4191ad1014e029801681170e5c65140778ada382a00dc04d0036022c13e407585a6166c2b685250bb237c4556804f8a4a13cc27783970a1a1a9c07a8ffc8037006c41c8747009e212200dc07710861664026856d00ea20f405b82a118ae37c400d84ef040e0b7c1678217102e0adc19988128037143403b8075009a15b44218599107a149435186df016e0a8415c801b0a8e155440b40b780ee01d441e8843107e02dc10384f3072e277205bc075107a2e4c0264075816e09f41908074819730a47a840b7907e204c026810d00ee210c2cc8739053e2c6c40b407d9bf215746344077907e01dc424814d108e0d44026846100f9022e41f87831a2e210203ec81303ce046439e407385ee01ca03bc0770542013e02688130b2e16a4027883f0f062c5a03bc32500eb01344098e5f0cfa195c661883e80e704640f381c903f101c62b5859e809f1ce42938525102e0cdc41e40299266219c04288be804700a4011804f0dd614446cc8e630f5500a60148023009e1bac039807100ea1f5c15c8d990b121ddc3b38557016d01ce02786eb004601cc6cc879880e7013c3758663004600a403a80730aea33ac5e582270b0901ce02786eb004601cc0c5858480e71444011406f8356085a027c66b00de01f4045804f0fba062414f87b2809f01f403b80730d763d44045866b009e1e043f0846505cd013e037829f009d022e315807300e203840388107005101f601183dd00fa02cc32b864d040e0644065407d87ba022c103807c811702cc011407d87ba195c315807d1596047a03ec6bb0cd600a403780750eee022c6ca807d0ef10646038807504b100a601180290b12008c2ba818b8ae61e8a0c4c4650f09047e03980710e823dcc3cf408b80e601dc08f40298dd6) (ReplayFast.packedGroup 6 0x7472d816b154618244aa85250a4e2e644ba88c7024b224c0134057840e277c07c86eb0cae396c34f81090b4a2a8c4aa8239063606dc02b88c6821311640c584eb19d902be018820700c20ea44ef80f90dd6195c72d86e90d6a1bb42b48acb130a25544be82df0b2e11548448f93004e125c4ba8491074901860248d3f0062012427582070b161bac0d58103021e03fc32b817b009a005457b8215097e133c26f806102ca05741cd8e310166353c092841107560682030c9a915ee03fc72d84df02ba255c16f8e3105aa049409b86211dbd0126018801509da037c1cb80b3004e02bc0248ced00c237845c7842f168e123c10e40619fee37fc0538263061607ec54f8d1480933a641fc84911bfe0f5c053804904c501362c18031002a145417a812f009a01840bd82071546202a030ce53002a01840848af914ee20ec186404d8062160c17a804d002904be018858305ea00540aa804d825e01320aac583002a00c417a820702aa04be030812e82ab14540aa41ad873a37445e381ad1d5e1a4a0d6c39d1b2106ae57087e482ab36c4416412f9ca6118c57c400b801617441b98f631c4103e64ef8e630abe1612059cbb1064500c605985111fee13cc27781ab072e0e8c4ef80310b2e16642ce8553004e161484180f90dd61bc4295824f0bc22dd42a34031802a00c40598ff709de06ac4ef84f307462dbc0978027066e14441cb858b0dd61bd4355868504020c8c38c88c711d6055415a801d112e06da097c0a72106091c54f8bf2806314444ef84f3072e15a40d6858b0dd61bb433586ab036a009c191812f0aea2e0c01888ea836b14442c586eb0d5619ac4ef84f3072e02cc0539083046a0a74102843b0d3e2e0c22488c711d631e4466404790b2212c023884c8063214c01888cc835b144400a858b0dd61aac279839701663fdc27781ab0746277c07c80270646160c0d6851b07e60fb41fa81b51d0e0c7422e8279181635920d6c9df0a2202cc7fb84ef035613cc1d180f90b161bac3558397004e0c8c2c1852b035a06a411a801d0a423a1c1f681b585e60d1c4e98d48835b14442c586eb0d56009c191866b13be02cc0d4801d1d0e06dc4e981c1187d06a62c586eb0d56009c19186f10bc21a5c32b89df1732152c1e1822b1899065e63a886880431244013400380062b2c010887282d7277c49d8acb130905564ef8b9911d505164ef8027064600746b9814511d6082c49d414593be0c8c00e8d7319bd044e2c3876f0aea26141a4897a8047066c011402f806e15bc1a88015005e143c008402f8b060bd40a2814f02aa04cc2878a6d183e33446378ba70dd600bc0c380c5032e039435584a7039618dc31a860d0be6044c34a85d480ff12b40b8807e815f168406f84ef1fee009c0da8c9d153e05ac0ac83d7014e2b440d48f71138a02bc7468561006505ae0da8ff701be327427681ad0282378454f85a1157600941c686451aee0e2c00a85a30b42311c0dd803303a22df40b58d490a2a2e1a0dac8df036906ee2d0829b0ba206ea0dac5a30b423fdc1c78f9f05d6271428d8521090a122c0da8311132613446b281d189961bf20e7c26d06dd06b62d18a570b4206b47cf857f1bce06b41c78c1d006612120d6c57f09da13bc7fb80a1210606a41368509088a0fe47b84063864a0a4a023ce630dd619ac0e74027804e00f40314027835a011c013888f036e1f0c4b24027835a277c013898703a20c9c5538abd10e107462c481c18b2e15a437586e90dea1a8c6d0868506ee33920d6c9df004e261c023891911fa0c9c1bd41659aaa2bec1dc8d5c808f00f40238063928e22bc031898d14022b645054063821a2802023c0470016009c2b8859700c61e3447e8165053e3dfc48486eb05ae0cb43358c05045a0bfa031c00b004e15c42cb806302cb14440b24063808e0c7400580270a2215c47fb829f00c6398c375866b0cae13cc14f81f1046a06b463c8880835b21c40bd897e82cb02cc10385870a4a24bc6d88976808f002c01385710b2e14440b28b83008d05965c188ba8003097c000404b82b2012c0ff851c81bb03740f4413d9a8e00542758d45077235247748af281b3304c2a08b00802b00f400a813d03a206b200ac13d02ca06b42ba856913be14442c286eb0dd21bd4376866b1b42005406c81c111b9036609e8165035a277c06c85110aea161437a868506a2010c1148e5e81b30d4410385111b3236c437a83e101b106b64ef81dc82cb04f40ec85111b3207440d68911164e05940db41ad8dd23684375866b0dda04f42b4800b002a36c410380b309e60e5c0d688dd11ae33a441841ad872e04f400586e91b421bac355866b1fee0c7402181f7112a07c411a8c7910f20db44ce4015916e24ac00a8905035a0a3a00acff7002a0a7c7c9892083b30774005895e83a3149c00a9016827b04f449441858ada076209ec899030a074409e89c305f62a9472f867d0cae07820e8c18503ce27b40a681d083cf061417d813d138615b43ec80150026236c0f3820913b61ea40e642098ada083a0f3c18503a327a406189e0830b26940e8818509e60e5c07689e083a300540c28207168627820c2c1d10a4e236a09ec9291132061446d89e1021a149c09e418583ce27b410489a50fae226474381848413079c4f68929113215b400a89e1198637c47c98e8713b5)))) (q (q (ReplayFast.packedGroup 6 0x442c586f30d92000c17980050016005c26385df037a00ac275802300ce00bc594842f086e0a446188027016a2e6448f88c1053e1c8a017c4eb15ee2c2c27c8d2b1cde1472015c015002214542c1800305e600ac2178d688007005400881cf0b06000c27680df005610bc74c850908ba00bc08a402b89da0e5c00880150a2a162c3748da10dd61aac018804b0a5600ac05081448057012c29584ed072e004400a85150b161bcc36486eb0cae00c410381cf1fee0a7c02984c10352125c2f18f708007004400a851513be162c37986c90dd61aac32b86ed0062081c7fb84eb000600ac148829f004e014c5cc8c4d098e07948068869121e240c0c082d7010d00ae69f80110062000c21784eb002a277c02682070b0611740c880cf006e2afc71b8b451c4203241b9814f16c2306a011c4eb002a02b40ac85351c6e146c20f81908007008c0ac8011002a14542c586f30d921bac32b804d0062081c7fb8003037a07540ed8341017e09142638052800700c410380150022008c050802700061b6c0ac8c6d09d614542c586eb0d76195c0e780471d1a3a2c01d802b09f2146c1e2804902ce2d545378225125a2bc45b28181118901267a88473003a126c0b5402b802a2d4c0bc80a90055000e28a89df0b161bac32b80490ae239c42c586eb0cae000a024c19710ed011e01886db00460284013859902b231b42758011002a145402682070a3a14ac27c802b015205e402480470296056c5a9404793be011c18c8315062e0c7c16786d9147e21a2023c0470e3101262c180411c7a0142015c583086e38dc0284023806237a463684eb0022005428a80230056147427c84f70a4210bc4ef858b0dd6160c1038ff700920c64241856500aa014622e812e8093048c06b8150805700c4745803b002213ac69f80150b060642011c031040e277c00a81230a2a009c2cc81128023013409980150062073c25f805706a2077c00884eb004632040348e45005631b436d8e9f00923c9c7e681ed04720c642478d6b01c62d4c0c5812f080e296c10c809b06be0524264863714e62a64586861305d21caa015ce4500d213ac0ef85d106a204cc00a81cf1fee092c7438dd9063a0b0412e848f0a3a148411780e309ee2cfc4c98dc307d6062c097840714b608640c98339029200ac26a8a7315322e2417481c2804700c40e7801500ae0044275804d03be17441a884bf0266277c0118e8706fa376418e848f06f2038c02e85350a6e13dc12f805b0a4209d437c811d135a2ae4060817f025e296c10c8aef02921324028827f044a2c345438b130145016e12580151d1a090c710834f1c6e10cc0c9805a80bb092c00a851b0a3a3da48188e8d1ca238841a783db1c6e10cc0c98dc300b7101c52d821915de050c26a822514c9008e01881cf002a145402b801109d601340ef89df040e31b46f486db00923a34745803b0046124c050823902fa34fc11c89b916a6060c023c527008d008e01881fb09d601340ef85d106a2005425f813313be017428d802304723f346f680ab017202f45a084331e06101c52d821915de29cc098858d1532039404840238ba212fc2d2848f06f2038c1ed821f0d86016c2048a5b04322bbc4968b0d00a2163413f802280bb077c2e885690a5613e427b8d2717fa08e418f848f1b4e009c0c48280809300c46f481cf002a145402b801113be081c28e8521126a14ac27b804907b6123c11c869f0b0a1bac37886570bc2129429d81fd1171012624980a1047207aa008c04d03be17444ef80150a2a13b406f83970022012402e8e8b03ea314428e83a7014e3e841f6852b0926009c27484e70166054c24b82611155017602681df01be004402484ed072e17444ef80150a2a3a1c6ec831d03923e7c4b1848f06f2146c2908027063e38842958e8d01663cbc36c8715115501261b38ed71f3e329c6284011802a14540268011197e2b040758e4500922e5c005886101aa061c3928c0280af160c17981cf00ae01846b28b290b1d015e01881cf009a005428a858305e60424275858b0de21a5c32186eb0d561a6400580050266277c1038d3f0d3e049c0ae805d007600dc6dd8057046607b40d682b91225057602884bf15ee2b5c26784df05720aec157822507822bec55880f9123e0eb425080a2824f0b141348c81024e062a084c01509da00446b68ac1058a09a44f88ef50211048e06b8272822309c4088827680ff0904053400f801e0f5c54f807f0ac2023c0914155890a009a0a8c5690d461dbc64b414d8a2600520a3c39d002904fe4d88a7b127104f62b686fa81fb03f464441378ada1b82097c5310029047e0a684b1023d03e64468917025e03e40db412f821a06da095c14d004d03e600a87c701f2149429389c711a60a7c4cb80c30256236401340f98bf206bc1cb839d0b32271c1488026815f005c433890d1a26250202bc1a51229002e0188057157e015c0058031009a160c033c501028e05440338ee91801019e07f8160801700c402e89df002a1a7c0338ee90015019e2c286f10d2e0e5c1e1400b809a01840a88147006200ec03384bf151201a409989df002a02bc60082511c6e03040058c31027a34ac65d8c55163a0d4c4c540af9a7e0042005c9a700150186280803080af015c6b68015006213ac09f40578062081c00a806101f21bac32b80af00ae) (q (ReplayFast.packedGroup 6 0x149432d8df10c86193c2f0886d0462039c2a5805b042605942958581051a00d411e850a811b1e1c159808d02c900de04f80c1019a1e1c56d80371d0e023681b805f030604345658c3901c900de04f8adb006e03040a681df02ca31b4159808d01e22b3c5d3408d8ba2124c76b84e909ca302c18c80411a7a2d4201bc09f029a077c07f8ca10302061c6428b77006e0232060c45b0371027e01e8150812702ac10580a2811b38c4397401b804e02d400d8093013e042402681610119027e0988216811b15dc2d8808d0e11024e02f80ca8037030401380b50ba202bc02f802b02c2024c24984e703be006c04f80aa812700a406b802f005602ac0a385d10126077c273818306461abc35986a50c6206cc0c6846d16e240b466340938126054408c902d01a22f42060c05f0182032e06b80af005e00ac81780d7028e02aa060c05f004e02d406080af0056058437d8da1015a01340b085790b5e0234428889701650306056812b037a1744017802b02c204c409781750156160419d833d067e16fc059816908e20c040cd866f0ce2193c31786bf1ea210340d080d700520f1c065818f046a349c08581010a72095c0f780c10556055a0d0c4930685009e02f802f004e02bc5db8027063e05d40268327015905d62c081a6815f165c2cc812b0099023629581a90a35020e33e8e81005d009e00b802b0342017c0e380af0166020c0138013005d009e1a8802f0262165c2cc804d0042009c0d4817502e6055415b81930a42146c14e82470a72187c012808d0805020e0158017038e017c01780d701062c220d0c01706a2017c01781670342166415b80270052025c51c821b1439009e01081a9004d068602f802f0056005c0e3816115b902be015805f005e05842cd8ff90b3e19f4318859b05f6005c0e381610316035c1ac82b7069a0bf4584405f8056058406e800f0166017c06b80af016a3fe433e81c10b362ccc724812b02d206820e0cbd5002d02be06e80b302c202bc7fc86cd001e070400785cb06e107060958baf002d02be007805f01ba02bc0dfc581051a0bac0d2c3eb177502be06e80b30b36058437d8df7015d017e06e80b30b36003c01581610df637dc02f85cb1bb60084055858102d23f2c24b85c3015a0c7c09a405f81ba02cc0b0805f00563fe433e801717aa02d202fc00f01ba02cc2cd802b02c204ac7438169016a06942cf401580be00520ddc39b002906d62348494835b11a4223417d88d205f2013c489004d06ae245802683530f5c013417382e6009a0cfc3d9004d05c60b88026832f11e4013417582ea009a0c9c443004d064622280268307123c01340a59fee02920b5cff7052903c612580f082833fdc14f41358b363bda079c10901562f1c00a40dd8fae003a04fc1350211003e026800f013e05841218141016203dc117802714e202b428685790dba127c084409f81ba02cc02681610f0e027c247903701e5027e026878702c2005c04f810881bb1e1c013804d0b2e058438086bf01ba14ac28d83c508de0422079c0f30169037601381610f0e0f44084400f80560134098829f0166003c06e8016801f04c414f80b30f5200ac0268e87001e02d40c8802682c304c40b0852501ae0a7c3d4816b009a060c0c9800f002d05ae2998197016a149406b816102620a7c059802b210605ac0cf86c1034b19cc0d0c6ff0159067e29280d702c204c414f802b2106146c1e2816b004e11d42208108832f149406b816102620a7c05987a900563a1c00b8183009a07342e580270156160405681970b7e170424b8888832f149406b81611d0e005c0c185330099064e01380b30a4a058406b8183002e00ac74380b503230c945af8108801f124c1eb83d3138a003a0c1c16102620a7c0c180b28317092c0b080b30b361e1c380818b0d62009c08480ab11b2378a0c5c24b02c2005c0cf810883131e1c7d141838056037601f8108812f08440158029016a071c04b80dd05922db203fc10d01c9003e03f800f0049018e031804682ff0b4c168805282f719ac32b8e5b15ce3c02001c003196104fe001813e815f000c0574073800601ca014c003005103ee00180fa819b000c066401b8006006a0bcc003037d05ae00182ac81e3000c07840938006024a077c00301dd0596001896c82c3000c452415d800616f20adc00317210566001828482a7000c65c415180061e0a0a7c003047d052e0018b788293000c62e414580062bfa0a1c0031b8904c60018794825f000c3c8412780061d6a091c0030ec1047600189fc822b000c4c44113800626d2084c003128103ae001899a81cb000c4f940e3800625e206fc00311c1035e001893281ab000c4fb40cf80062722064c00313f102fe00188a2817b000c45940b98006215a05ac003123902ce001890c815b000c48040ab800624e2054c00312cd029e00189828147000c47440a1800623c204dc00311a9024600188f2810f000c4c7406980062762033c00313f5018600189be80bb000c507405b8006282202bc0031355015600188ce80a7000c4ae4051800626c2026c003129d012e00188ca8093000c44840478006221201dc003116900c600188ec805f000c45f402b8006219a011c0031159004600188748017000c45440058ace108c0588395063602c4121848280073fdc2c181cf00620054026851513be) (ReplayFast.packedGroup 6 0x1604299828d0b560c7c1ea8235034a148a000c017002a00a40004035800e036401a802f016a0adc16282f3015a28d46c24035806a00e6050820b000e03645b94035800e0c4c003859b01b2026c04b8b73040e13bc28681368003160404c80008013156c01a82de800f00e40038747001100465d080108013002416282f3146e036451a86e50bc20332004c2a50012054a003c03901b202cc02a820b056615b4299851d000e08d4075806d0ab636b2029cba9022900e601c859900a603742b680d90b3e197c05b405381b202cc01c858101fe022a01cc2eb0fae02cc2b6812b00ae014c07080eb05e600e415c8a43195a28da070c5cb1bb6065c1b840d982b603643eb80d281b314940728161017e0b4c2cd8df9021a345c29280d48193149406440a58042376a00cc005003205cc19c831b18790066002801908460afa007c05d001e016a03fc0210805003e03f8e16800b003c18d82430222081c0528005014e06dc06c805a800b029402d80dd0ada165c2ec8df1028201bc2b18004814b037407080f3014a0b3c2b1825f01ba0bcc51140e181c214940a0806681c33fdc06e856d0636090c29081410a3a0b6c08881c901c213dc295820715220014609819f1be2315c07140f5804206a420040f3807600440c2804881e3039408680be81d301fc02d40e784ee0fd429040c785e6031a068c20b009502c62e585bf0a7a2da204bc0070a560bec28e85c917f6160477f811f0b7d006e01782fb0316172404b84970f0e16042e1831f0035025e01782fb031604ac0a285810f0e0bec0b68097078a304450b801f0359025e0958161061d01c60b087870bb21ab4079404f81e201c402480cf016a15b4058859f009e025c32f809b016e297407540b18b3603ea04bc6e5009e1a9410383e718ee04a2038c0710162035c00b8085013200bc0148097056e286c50e80f4816301c406880870022034405880f1038e160402585a1056e3a040738683092e3ffa068c0f100e202c406885a10b0203a42df85c30a560c7c08082b701421964051410182de1fe483a40e980e206d40cb82ea81a315b42d080bf017200e415b85590b02002c07380d1025a1b32073c5bf0b8614ac18f892281a32ebc05e40b181e202c42cd82d301ce37e406840b180e23fdc0da80e905b6010c058819f152103a6038804700a201ac15e8112816f03a40024071830601c407d8145016d03ee2c0825f0092052c06780eb0fae02645d6809a816f03ec0388581030603c405b85990f0e167c32f808b000a03fe023810d00a100160028bdf0085022e3c385990bb21ab42cf865f16d60b941678207000a13cc0458050816f03ec0788787030616642cf865f0b02097c2d080b70b860c7c5db80b90146037e686804a816f02640c185990b4a125c265830f078a148428d82350a5602dc06f80b90146057457e80ec81f7060c2cc878701e2017c05a8027028a00bc0148497056e0cc463b830e80e31e1c0c180f100e200ac05a8027028a109a038c1830b3203c42d280fb0092002c0388b730d0a19cc07f80b9049a004207fcb73040e2ad400840fb830616643c380f10df6051408340f182b603840b08d890486034c07881830a4a02fc06180e481e305842ce80e701a2330c32b867d0a4a2f5406440e7841202fa070c525019d034e292805681a3082407240cd829a1532060c0c101f1032e0c9819f0355030607d8108813f0ae406740858f0e017a040c17f05c101fe026810d007500d676d8b04802b027c0608787002a021401a8e8700fe017a01ac09f0182059406580cd013e0304042801501960434072803502ca077c0408187041605343c380d301a2133c6678c9f09d607b2069c05b0b2e0382068c5810926174409d85db0b8610ac59640cb813e030405781650566149c0a68188810b005404f80c10a4a032c0b2808501a202ac08481470389034604280cd891a0332065c09f018200543c3805f021a047418e8525029a077c2e8808d0b32046c62b8fa30cc637c41528379019a0c7c168857b05da2b2a046c5d1006f060c6ec4015813e03040058023087a0054095803b0b2e00dc04680be806f027c060802b1d0e225c01b4015813e0304015800b021e040c093814d019602fc74381650a4e0acc1058897008e317c0ca865b0cba0054321864f0d6208c412d8255064607cc04481bb027217c2065c5990016008c21e808d8a4a051c56a4035813e03040a68787026600d401580cd05a202342498183017e032c02381bf0a4a166401d8579065a21b42d88ffd1f4604d433282830a5a0aec66c82ee8197027c06080350016023424980bf028e14940a680cb1ed2090c29585210a8a0f1436f869907c5032e04681830b32027c0608035019502360468f52819700ac066802d02c9023604f80c1006a00ac18c831d006f011c1898164806b027c0ef80ff033a027c06081df01fe17440668035006e023418e903709e632cc0c18b8f1a22010c6f0831d02fa088c7a58fa101a6180c1758e20811b027c060814d0f0e05940ad82b301e212340578fa2806f00d404f81df01fe174424984f309d23fdc0eb83ed138a303201ac09f006e077c07f85d109d600d42498e8703c6139463686d10e5d00d6103809f018203343c3808d006a043402f80d700522b3c0a38b9d1a662e2a01ac0cd029a1e1c05580e51596))) (q (q (ReplayFast.packedGroup 6 0x1400a8003001a001c0958051022616646384027804e00142e880030062016c03080410b32060c7b140318b2e001400a800d01762ea40684027801a00ec2cb8010800715b4006859b05a6009c2cf865f05c2001400a8002804f009c2b6800d0b361c0435882d3001e00c404e8df9004500c6005803f0239009e2cd856d001a009c24b8e3a8053028c0b28e170061009e002859b0ada003437d8e490b02009c2cf865f05a60bec01c80931bf2004600880b8804f172c2e1831f1e0208d46848001014a3ebc0b4812301610096006813f02b206ba009c02900a60422002c0050026009c0a58049036e003401280690b2e01f2012c00101da0e5c07c8c710b320092009c027000a052c00680a91752165c2cc859b00d203ac0928000800b009c2b6800d006a010c009800502b2167c32f80388027010c01a8013004e0034022803b012203b45a182b7072e1664004802500cd0116021800d004e004c2b685970b3e2d0c32980b91b1e08d407b8604808700340138207008613cc1cb820b01dd010e01a8027001a00140ac80430076053c0314043804e003401a800502b201f400940358002004c0138043006a16642cd85590ab6011c02282df0cba1ac40a08fa900490116000859b008e081c03c820b017100d6021802700020f742d480130ada00342cf8685008a02e415b8bb71d02082c2b6859f0cbe396c5838034808b00040b580430002053c23380bd004e15b4006804705260c7c71d8497181d010e0138013001a043407683970086299c05d4043821a2c0a009c0430026081c022800100f2024a022c0130086001404940138572010c013800b0ada0034022805b000a165c051859f0176068c00983330d0a194c082832903f20d6a022c00d014e15b45618acb0b32195c095867d15be0072021c02700a20ae42b6800d1b0a029a013c0ab005602d42b5800d00be009c0178497056e01140258109087a010c0278aed015e01ec00b404f8ad6017c041404b8ad6009c24b800d009a165c576870d09b602b2022c56b004e125c0068109008a1d2c00b4045815e31c2021c1c7002e0604427812a8083003402e8163009900d60cc86e50c9e02ec6d6825b021e0a1c0628089066a19d42f840338b2e156c01482e3007500a62cb805c804b06a401084f301ea0104202401f8362345c1058054801b007c014800d0a4a035406c8067004a03dc11b40258a4a0364033824301a600fc05f401f8052003425f8ff70f52007c01a8043004206a42d3851b0a4201b4012819102aa10a42db8032808700a40b08141008a03fc02186b30cbe0202022c00d008a2d3408e800d008a2d340b0843f0046041c0904045805205840a0800d078a148411a80450ce219747af816908da002c5f4839709e6081c01c4045878a148411a8161001a1ac436484c1093611b42358f5f0cda37c40148161028200e410384f3072e0bac224805a8087014407f900c8073396c07f82e4806b3fdc014800d003e12fc01a85a504ce117418e80730f5205040d4807f0072295406d8f350e4a057a01acff70a4e00a40b0831d006a053c2d28141001a250c5a68169078a01441758070806b053c08e804f0285007e0a0801f11de090403a80450a420c740a78267035201640be80c68053058429380a302ba00c456c804a801b3fdc0068029063a058401a81610052003429280e5019202fc06a808d0186015c0378043059e025201ac1411dae01ac00e4029801a149c0ad80a10926005411c852700aa058405180b9006210f48058cc2801b149c2ce800d0172028c0b0815d018210f422586b30cbe037a006c1611fee00a4002808b006a0034035c0bd00d6013e02780c30041022e002852500ce039406980bf019e330c32b867d013e39fa006cff7000a003401a849300e2011c024814f00760b4c047808b0a36148429582350b66127c011408f840e19fa045c32509e63e840bd82790cfa0a2203ac8ef041a09040734071800a3fdc027806100ea148407b83c5021a023c52c807080eb3fdc027810d087e01d41e2808f040e13cc1cb844d01161aa2047c2e50caa022e6fb846f022501d67fb804f0a3614ac038839704ca13ca038c10d087e113435486b31b42197c17081130aae2c62036c3a304ca2e12006c4930f5206a44e2851b0a42090401c800d02ee064c012400d892606440b881550ac2023c006404f8f52330c061865503523924290823504823d7c0b38039819606ac0c88024806b001402d81b7001601440a482d30572397c07e867d02d219ac0d48a6b189500a60008581028200a409584931dce05140a78039036e0144083867b006900e609585c904060434075900d0d661a1401ace5f063e16aa014c0010282007405e806b018606a417540078002124c2e48f62800300a4036800b00020364003859b0072013c3c386fb1c9217646f88581006a172c56982cd092e170c18f82a880db000406c80070b3600e402787870d46160401a843d15aa3d540e9404f81ca03c46384039800e166c084820901a900d601a80d9000e166c3c3859f0d0a033c0038d0b01c500d600380750053001c2cd807101ad00060008007002e03640018a7a800300040428001005200d40a780070256166c06c8145020e04f201ac5c9009e169a014c001000e02140148887000300d40008039000e00a600a812b05f6) (ReplayFast.packedGroup 3 0x1a8c3868005002209bc1218ff702f2003c07b84a90bce0474011849b021a01dc00c4011801600242b6800d1f3600a2005c005063200242cb859900160244010800080170024005855b0ab216642cb800504de3fdc0748019040e1b4a005c59701461f5c02d40098006001412580110016014404983190566004c2cb85990012016c07280218b96007e01085a68027004401680a68023000c0088113002200140068023021a1d1c0094011802200143a3824b000603fc00f4011887a092c006803318d2004200ac005004e00542e88599006d005600280270ba200542b6800d0b3e197c040811716d60b3c0374027804e)) (q (ReplayFast.packedGroup 2 0x3435186df005e0acc06640018012000c0558787000a003400085cb003602cc18c81090056001c00b8065003d00260428003800a00342b680030012002c07f8055001e00946f880011af60292007c003001603fc040400b801600542b6800d0b3e197c007801d017a3434043400f8ada003400585d90d5a) (ReplayFast.packedGroup 0 0x1e80090006000402685970f0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24227 : (runProg 6 (evenMask 217) (s24227,get4 s24227 0) p24227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h78 h84 h90 h91 h100 h106 h107 h114 h115 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u50 := (R u114 Z2560 114)
  have u51 := (R u115 Z2613 115)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u115 (R u114 Z2535 114) 115) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24227 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5766 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u118 118),(R (R Z7132 u28 28) u40 40),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3385⟩,⟨⟨Z247,(R Z4971 u78 78),Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z6744 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,(R Z7303 u44 44),Z2336,Z2336⟩,Z3617⟩,⟨⟨Z447,(R (R Z5325 u90 90) u91 91),Z447,Z447⟩,⟨(R Z1470 u30 30),Z6849,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u115 Z2649 115),(R (R Z7593 u28 28) u44 44),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3876⟩,⟨⟨Z653,(R (R Z5466 u91 91) u106 106),Z653,Z653⟩,⟨(R u1 Z1663 1),Z6965,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7810 u40 40),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4789 u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R Z6081 u40 40),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),Z7170,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3445⟩,⟨⟨(R u7 Z316 7),(R Z5004 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z6769 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2420,Z7409,Z2420,Z2420⟩,Z3670⟩,⟨⟨Z503,(R (R Z5352 u90 90) u100 100),Z503,Z503⟩,⟨Z1554,(R Z6876 u40 40),Z1554,Z1554⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7650 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5524 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u50 50),(R Z7018 u44 44),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u126 Z3202 126),(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4874 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1056 117),(R (R Z6549 u28 28) u40 40),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),(R Z7210 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3505⟩,⟨⟨Z334,(R Z5207 u90 90),Z334,Z334⟩,⟨Z1222,Z6791,Z1222,Z1222⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z7454,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3741⟩,⟨⟨Z578,(R (R Z5388 u90 90) u107 107),Z578,Z578⟩,⟨Z1594,(R Z6896 u40 40),Z1594,Z1594⟩,⟨(R u56 Z2882 56),(R Z7727 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z4063 u78 78) u91 91)⟩,⟨⟨Z770,(R (R Z5588 u100 100) u106 106),Z770,Z770⟩,⟨(R (R Z1843 u40 40) u44 44),Z7062,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R Z3259 u125 125),(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4942 u78 78) u90 90) u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1105,Z6723,Z1105,Z1105⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z7267 u40 40),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3572⟩,⟨⟨(R u71 Z370 71),Z5266,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6824 u40 40),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2500,(R Z7522 u28 28),Z2500,Z2500⟩,Z3829⟩,⟨⟨Z595,(R (R Z5433 u91 91) u106 106),Z595,Z595⟩,⟨Z1638,Z6932,Z1638,Z1638⟩,⟨(R u121 Z2956 121),(R (R Z7754 u28 28) u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4116 u78 78)⟩,⟨⟨Z804,(R (R Z5670 u100 100) u106 106),Z804,Z804⟩,⟨Z1934,(R Z7091 u44 44),Z1934,Z1934⟩,Z3335,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4735 u78 78) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,(R Z5788 u106 106),Z869,Z869⟩,⟨Z1977,(R Z7147 u40 40),Z1977,Z1977⟩,Z3412⟩,⟨⟨Z269,(R (R Z4979 u78 78) u100 100),Z269,Z269⟩,⟨(R u7 Z1145 7),Z6749,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2345 u125 125),Z7325,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3633⟩,⟨⟨Z456,(R Z5332 u90 90),Z456,Z456⟩,⟨Z1476,Z6853,Z1476,Z1476⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7601 u44 44),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,Z3880⟩,⟨⟨(R Z673 u30 30),(R (R Z5479 u91 91) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1675 1),(R Z6977 u40 40),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7828 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4797 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z980 20),(R Z6215 u40 40),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2023 71),(R Z7183 u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3451⟩,⟨⟨(R u71 Z320 71),(R (R Z5019 u78 78) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,Z6779,Z1184,Z1184⟩,⟨Z2429,Z7416,Z2429,Z2429⟩,Z3707⟩,⟨⟨Z519,(R (R Z5361 u90 90) u100 100),Z519,Z519⟩,⟨Z1563,Z6884,Z1563,Z1563⟩,⟨(R u62 Z2792 62),(R Z7690 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3983⟩,⟨⟨(R u71 Z733 71),(R Z5532 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z7040,Z1765,Z1765⟩,Z3211,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4903,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z6653 u40 40),Z1070,Z1070⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7223 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3524⟩,⟨⟨(R u7 Z339 7),(R Z5214 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u120 120),Z6804,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2481,(R Z7469 u40 40),Z2481,Z2481⟩,Z3757⟩,⟨⟨Z582,(R Z5396 u90 90),Z582,Z582⟩,⟨(R Z1602 u91 91),Z6900,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z7736 u28 28) u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R (R Z4075 u78 78) u100 100)⟩,⟨⟨Z777,Z5606,Z777,Z777⟩,⟨Z1893,Z7068,Z1893,Z1893⟩,(R u126 Z3293 126),Z4439⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4951 u78 78) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1113,Z6728,Z1113,Z1113⟩,⟨Z2295,(R Z7278 u40 40),Z2295,Z2295⟩,Z3589⟩,⟨⟨(R u1 Z398 1),(R Z5275 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z6831,Z1358,Z1358⟩,⟨Z2506,(R Z7547 u40 40),Z2506,Z2506⟩,Z3858⟩,⟨⟨Z609,(R (R Z5443 u91 91) u100 100),Z609,Z609⟩,⟨Z1644,Z6938,Z1644,Z1644⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7761 u28 28) u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4199⟩,⟨⟨(R Z808 u78 78),(R Z5685 u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1949 u46 46),Z7099,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3351,(R Z4559 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4743 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5837,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7153 u40 40),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3424⟩,⟨⟨Z292,(R Z4989 u78 78),Z292,Z292⟩,⟨(R u71 Z1158 71),(R Z6754 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2382 126),(R (R Z7357 u28 28) u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨Z461,(R (R Z5340 u90 90) u100 100),Z461,Z461⟩,⟨Z1490,Z6860,Z1490,Z1490⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7613 u40 40),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3885⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5508 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6990,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3117,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4814 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z6409 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2078 u100 100),(R Z7192 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3458⟩,⟨⟨(R u71 Z326 71),(R Z5035 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),(R Z6783 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2437,Z7436,Z2437,Z2437⟩,Z3713⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5366 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1574,Z6888,Z1574,Z1574⟩,⟨(R (R Z2851 u51 51) u53 53),(R Z7707 u40 40),(R (R Z2851 u51 51) u53 53),(R (R Z2851 u51 51) u53 53)⟩,(R Z4011 u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z5549 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u51 51),Z7046,(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R Z3234 u64 64),Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4926 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z6705,Z1088,Z1088⟩,⟨Z2200,(R Z7249 u28 28),Z2200,Z2200⟩,Z3533⟩,⟨⟨(R u71 Z362 71),(R Z5237 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),Z6810,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2486,(R Z7484 u44 44),Z2486,Z2486⟩,Z3762⟩,⟨⟨Z587,(R (R Z5419 u91 91) u100 100),Z587,Z587⟩,⟨Z1606,(R Z6912 u40 40),Z1606,Z1606⟩,⟨(R u57 Z2937 57),(R (R Z7743 u28 28) u40 40),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨Z783,(R Z5616 u106 106),Z783,Z783⟩,⟨(R u117 Z1900 117),Z7074,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z3306 126),(R (R Z4474 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4958 u78 78) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u118 118),Z6733,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2318 u46 46),Z7293,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3595⟩,⟨⟨(R u65 Z422 65),Z5296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,(R Z6835 u44 44),Z1439,Z1439⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7578 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3862⟩,⟨⟨Z638,(R (R Z5452 u91 91) u100 100),Z638,Z638⟩,⟨Z1652,Z6943,Z1652,Z1652⟩,⟨(R u57 Z3019 57),(R Z7771 u40 40),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4227⟩,⟨⟨(R u1 Z814 1),(R Z5710 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z7104,Z1954,Z1954⟩,Z3372,(R Z4591 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4784 u90 90) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z6017,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2010 71),Z7161,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3430⟩,⟨⟨(R Z298 u78 78),(R (R Z5000 u78 78) u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1167 71),(R Z6759 u40 40),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2402,Z7398,Z2402,Z2402⟩,Z3661⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z5344 u90 90),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R Z6869 u40 40),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u117 Z2761 117),(R Z7625 u40 40),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3911 u90 90)⟩,⟨⟨(R u7 Z713 7),Z5514,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1713,Z7002,Z1713,Z1713⟩,(R u62 (R u57 Z3130 57) 62),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4836,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z6515 u40 40),Z1044,Z1044⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7197 u40 40),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3472⟩,⟨⟨(R u71 Z330 71),(R Z5197 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6787,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2451,(R Z7446 u28 28),Z2451,Z2451⟩,Z3733⟩,⟨⟨Z551,(R (R Z5380 u90 90) u106 106),Z551,Z551⟩,⟨Z1582,Z6892,Z1582,Z1582⟩,⟨(R u117 Z2865 117),(R Z7714 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4044⟩,⟨⟨(R u71 Z749 71),Z5565,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z7057,Z1822,Z1822⟩,Z3254,Z4415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4936 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),Z6716,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2213 u44 44),(R Z7255 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3566⟩,⟨⟨(R u71 Z366 71),(R (R Z5249 u100 100) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z6814 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2491,(R Z7512 u28 28),Z2491,Z2491⟩,Z3823⟩,⟨⟨Z591,(R Z5423 u91 91),Z591,Z591⟩,⟨(R (R Z1630 u30 30) u64 64),Z6924,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2943 57),(R (R Z7749 u28 28) u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4095 u78 78)⟩,⟨⟨Z794,Z5652,Z794,Z794⟩,⟨(R u117 Z1914 117),Z7080,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3323,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4967 u78 78) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),Z6740,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2323,Z7299,Z2323,Z2323⟩,Z3613⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z6844 u28 28) u44 44),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u115 Z2645 115),(R Z7589 u28 28),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3868⟩,⟨⟨(R Z647 u78 78),(R Z5462 u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1656,Z6960,Z1656,Z1656⟩,⟨(R u57 Z3031 57),(R Z7799 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u65 Z840 65),Z5736,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,(R Z7123 u40 40),Z1961,Z1961⟩,Z3378,(R Z4618 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4667,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5767 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1974 u118 118),(R Z7135 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3386⟩,⟨⟨Z262,(R Z4972 u78 78),Z262,Z262⟩,⟨(R u7 Z1139 7),Z6745,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2339,Z7313,Z2339,Z2339⟩,Z3618⟩,⟨⟨Z450,(R (R Z5326 u90 90) u91 91),Z450,Z450⟩,⟨(R Z1471 u30 30),Z6850,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7594 u28 28),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z3877⟩,⟨⟨Z654,(R (R Z5471 u91 91) u106 106),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z6966 u40 40),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z3071,(R (R Z7823 u40 40) u44 44),Z3071,Z3071⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4790 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R Z6131 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2019 71),Z7173,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3446⟩,⟨⟨(R u7 Z317 7),(R Z5010 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z6773,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2423,Z7412,Z2423,Z2423⟩,Z3672⟩,⟨⟨Z514,(R (R (R Z5353 u90 90) u100 100) u106 106),Z514,Z514⟩,⟨Z1555,(R Z6877 u40 40),Z1555,Z1555⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7668 u40 40),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3967⟩,⟨⟨(R u7 Z722 7),(R Z5525 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1744 114),(R (R Z7027 u40 40) u44 44),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u126 Z3203 126),(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1058 117),(R (R Z6551 u28 28) u40 40),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2126 121),(R Z7217 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3512⟩,⟨⟨(R u7 Z335 7),(R (R Z5210 u91 91) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z6795,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7461,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3752⟩,⟨⟨Z579,(R (R Z5389 u90 90) u107 107),Z579,Z579⟩,⟨Z1595,(R Z6897 u44 44),Z1595,Z1595⟩,⟨(R u56 Z2885 56),(R Z7728 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4067 u78 78)⟩,⟨⟨Z771,(R Z5596 u100 100),Z771,Z771⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z7063 u40 40),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R Z3260 u125 125),(R Z4434 u107 107)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4943 u78 78) u90 90) u107 107),Z163,Z163⟩,⟨Z1107,Z6725,Z1107,Z1107⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z7268 u44 44),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,Z3574⟩,⟨⟨Z387,Z5267,Z387,Z387⟩,⟨(R Z1312 u28 28),(R Z6825 u44 44),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2501,(R (R Z7526 u28 28) u40 40),Z2501,Z2501⟩,Z3830⟩,⟨⟨Z597,(R (R Z5434 u91 91) u107 107),Z597,Z597⟩,⟨Z1639,Z6933,Z1639,Z1639⟩,⟨(R u121 Z2957 121),(R Z7757 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4119 u78 78)⟩,⟨⟨(R Z805 u78 78),(R (R Z5671 u100 100) u106 106),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R Z1945 u40 40) u46 46),Z7092,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3337,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4736 u78 78) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z875 20),(R Z5794 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1990 7),(R Z7148 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3413⟩,⟨⟨Z270,(R (R Z4981 u78 78) u106 106),Z270,Z270⟩,⟨(R u7 Z1146 7),Z6750,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2346 u125 125),Z7351,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3635⟩,⟨⟨Z458,(R Z5333 u90 90),Z458,Z458⟩,⟨Z1481,Z6857,Z1481,Z1481⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7607 u40 40),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z3881⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5480 u91 91) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6984,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7843 u40 40) u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4798 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R Z6273 u40 40),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2058,Z7185,Z2058,Z2058⟩,Z3452⟩,⟨⟨(R u71 Z321 71),(R (R Z5020 u78 78) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1186 56),Z6780,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2430,(R Z7418 u40 40),Z2430,Z2430⟩,Z3708⟩,⟨⟨(R Z541 u107 107),(R (R Z5362 u90 90) u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1564,Z6885,Z1564,Z1564⟩,⟨Z2825,(R (R Z7692 u28 28) u40 40),Z2825,Z2825⟩,(R Z3986 u90 90)⟩,⟨⟨(R u71 Z736 71),Z5540,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1767,Z7042,Z1767,Z1767⟩,Z3231,(R Z4367 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4922 u78 78) u91 91),Z88,Z88⟩,⟨Z1076,(R (R Z6675 u40 40) u44 44),Z1076,Z1076⟩,⟨(R (R Z2159 u44 44) u46 46),Z7240,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3527⟩,⟨⟨(R u7 Z340 7),(R Z5220 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6807,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2482,Z7472,Z2482,Z2482⟩,Z3758⟩,⟨⟨Z584,(R Z5401 u90 90),Z584,Z584⟩,⟨Z1603,Z6904,Z1603,Z1603⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z7737 u28 28) u44 44),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R Z4078 u78 78)⟩,⟨⟨Z779,(R Z5609 u106 106),Z779,Z779⟩,⟨(R Z1894 u53 53),Z7069,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 Z3294 126),Z4443⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4954 u78 78) u91 91) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1114,Z6729,Z1114,Z1114⟩,⟨Z2306,(R (R Z7283 u40 40) u44 44),Z2306,Z2306⟩,Z3591⟩,⟨⟨(R u65 Z415 65),(R Z5276 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,Z6832,Z1361,Z1361⟩,⟨(R u114 Z2602 114),(R (R Z7557 u40 40) u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3859⟩,⟨⟨Z620,(R (R (R Z5444 u91 91) u100 100) u106 106),Z620,Z620⟩,⟨Z1646,Z6939,Z1646,Z1646⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7762 u28 28) u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4203⟩,⟨⟨Z809,(R Z5686 u100 100),Z809,Z809⟩,⟨(R (R Z1950 u40 40) u46 46),Z7100,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,Z3352,(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4749 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z6011 u40 40),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z7154 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425⟩,⟨⟨(R Z294 u78 78),(R Z4990 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),Z6756,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2388 126),(R Z7360 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨Z462,(R Z5341 u90 90),Z462,Z462⟩,⟨(R Z1495 u125 125),(R Z6864 u40 40),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7614 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3886⟩,⟨⟨Z705,(R Z5509 u100 100),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z6994 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z3118 u122 122),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4816 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z6411 u28 28),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7193,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3469⟩,⟨⟨(R u71 Z327 71),(R Z5040 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6784,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2448 u107 107),Z7437,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3715⟩,⟨⟨Z546,(R Z5371 u90 90),Z546,Z546⟩,⟨Z1578,Z6889,Z1578,Z1578⟩,⟨(R u117 (R u115 Z2862 115) 117),(R Z7708 u44 44),(R u117 (R u115 Z2862 115) 117),(R u117 (R u115 Z2862 115) 117)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z5550 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u51 51),(R Z7048 u40 40),(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R Z3235 u64 64),(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4927 u78 78) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),Z6713,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,(R Z7250 u28 28),Z2207,Z2207⟩,Z3534⟩,⟨⟨(R u71 Z363 71),(R Z5238 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z6811,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2487,(R Z7491 u28 28),Z2487,Z2487⟩,Z3763⟩,⟨⟨Z588,(R Z5420 u91 91),Z588,Z588⟩,⟨Z1614,Z6918,Z1614,Z1614⟩,⟨(R u57 Z2938 57),(R (R Z7744 u28 28) u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4086 u78 78) u107 107)⟩,⟨⟨Z784,(R Z5624 u107 107),Z784,Z784⟩,⟨Z1902,Z7075,Z1902,Z1902⟩,Z3317,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4959 u78 78) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),Z6735,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2319 u46 46),Z7294,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3596⟩,⟨⟨(R u65 Z424 65),Z5312,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6839 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7581,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3863⟩,⟨⟨Z641,(R (R Z5453 u91 91) u100 100),Z641,Z641⟩,⟨Z1653,Z6948,Z1653,Z1653⟩,⟨(R u57 Z3021 57),Z7773,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4246⟩,⟨⟨(R u1 Z823 1),(R Z5715 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1955,Z7105,Z1955,Z1955⟩,Z3373,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4786 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,Z6057,Z928,Z928⟩,⟨(R u71 Z2012 71),(R (R Z7163 u40 40) u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3433⟩,⟨⟨(R u7 Z304 7),(R (R Z5001 u78 78) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z6760 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2404,Z7400,Z2404,Z2404⟩,Z3663⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5345 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R Z6870 u44 44),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7627 u44 44),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,(R Z3915 u91 91)⟩,⟨⟨(R u7 Z714 7),Z5519,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,Z7006,Z1714,Z1714⟩,(R u62 (R u57 Z3131 57) 62),(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4839 u100 100) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u53 53),Z6525,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2083,Z7199,Z2083,Z2083⟩,Z3500⟩,⟨⟨(R u71 Z331 71),(R Z5200 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z6788 u40 40),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2452 u107 107),(R (R Z7448 u28 28) u40 40),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3735⟩,⟨⟨Z557,(R (R Z5381 u90 90) u106 106),Z557,Z557⟩,⟨Z1583,Z6893,Z1583,Z1583⟩,⟨(R u117 Z2866 117),Z7716,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4055 u78 78)⟩,⟨⟨(R u71 Z751 71),Z5570,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,(R Z7058 u28 28),Z1828,Z1828⟩,Z3255,Z4419⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4937 u78 78) u90 90) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),Z6718,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2287,Z7258,Z2287,Z2287⟩,Z3568⟩,⟨⟨(R u71 Z367 71),(R Z5256 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z6816,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2495,Z7514,Z2495,Z2495⟩,Z3824⟩,⟨⟨Z592,(R Z5424 u91 91),Z592,Z592⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6925,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2944 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4113 u78 78)⟩,⟨⟨Z801,(R Z5661 u100 100),Z801,Z801⟩,⟨Z1919,Z7082,Z1919,Z1919⟩,Z3326,(R Z4512 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4968 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z6741,Z1129,Z1129⟩,⟨Z2325,Z7300,Z2325,Z2325⟩,Z3614⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z6845 u28 28),Z1447,Z1447⟩,⟨(R u115 Z2646 115),(R Z7590 u28 28),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3873⟩,⟨⟨(R Z649 u78 78),(R Z5463 u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1657,(R Z6961 u28 28),Z1657,Z1657⟩,⟨(R u57 Z3034 57),(R Z7803 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5752,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,(R Z7124 u44 44),Z1963,Z1963⟩,Z3380,(R Z4619 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z859 u113 113),(R Z5772 u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1975 u118 118),Z7138,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3388⟩,⟨⟨Z267,(R Z4977 u78 78),Z267,Z267⟩,⟨(R u7 Z1141 7),Z6746,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2342 u125 125),Z7318,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3619⟩,⟨⟨Z452,(R (R Z5328 u90 90) u100 100),Z452,Z452⟩,⟨(R Z1472 u30 30),(R Z6851 u40 40),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z7595 u28 28),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z3878⟩,⟨⟨Z657,(R (R Z5472 u91 91) u106 106),Z657,Z657⟩,⟨(R u1 Z1672 1),Z6968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7824 u40 40),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4791 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R Z6149 u40 40),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2021 71),Z7180,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3447⟩,⟨⟨(R u71 Z318 71),(R Z5011 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z6774 u40 40),Z1182,Z1182⟩,⟨Z2425,(R Z7413 u28 28),Z2425,Z2425⟩,Z3675⟩,⟨⟨Z515,(R (R (R Z5354 u90 90) u100 100) u107 107),Z515,Z515⟩,⟨Z1557,(R Z6878 u44 44),Z1557,Z1557⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7688 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z3974 u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z5530 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1757 114),(R Z7029 u40 40),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u126 Z3209 126),(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1064 117),(R Z6581 u40 40),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2128 121),Z7219,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R Z5211 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6796 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7463 u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3754⟩,⟨⟨Z580,(R Z5390 u90 90),Z580,Z580⟩,⟨(R Z1600 u91 91),Z6898,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z7733 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R Z4071 u78 78)⟩,⟨⟨Z773,(R Z5597 u100 100),Z773,Z773⟩,⟨Z1871,(R Z7064 u44 44),Z1871,Z1871⟩,(R Z3263 u125 125),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4945 u78 78) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,(R Z6726 u40 40),Z1108,Z1108⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7273 u40 40),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3575⟩,⟨⟨(R u1 Z389 1),(R Z5269 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6829 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2503,(R (R Z7527 u28 28) u44 44),Z2503,Z2503⟩,Z3833⟩,⟨⟨Z598,(R Z5435 u91 91),Z598,Z598⟩,⟨Z1640,Z6935,Z1640,Z1640⟩,⟨(R u121 Z2963 121),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z806 u78 78),(R (R Z5678 u100 100) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1946 u40 40) u46 46),Z7096,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3339,(R (R Z4554 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4737 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z897 114),(R Z5795 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1992 7),Z7149,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3415⟩,⟨⟨Z286,(R (R Z4982 u78 78) u107 107),Z286,Z286⟩,⟨(R u7 Z1148 7),Z6751,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2347 u125 125),(R Z7354 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩,⟨⟨Z459,(R Z5338 u90 90),Z459,Z459⟩,⟨Z1485,(R Z6858 u40 40),Z1485,Z1485⟩,⟨Z2666,(R Z7608 u44 44),Z2666,Z2666⟩,Z3882⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5486 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6985,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3107,(R (R Z7844 u40 40) u44 44),Z3107,Z3107⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4803 u91 91) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z986 20),Z6307,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2071,Z7189,Z2071,Z2071⟩,Z3454⟩,⟨⟨(R u71 Z322 71),(R (R Z5027 u78 78) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),Z6781,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2431,Z7421,Z2431,Z2431⟩,Z3710⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5363 u90 90) u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1566,Z6886,Z1566,Z1566⟩,⟨(R u56 Z2833 56),(R (R Z7693 u28 28) u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3995⟩,⟨⟨(R u71 Z739 71),(R Z5543 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,(R Z7043 u28 28),Z1770,Z1770⟩,(R Z3232 u64 64),Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4923 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z6677 u40 40),Z1077,Z1077⟩,⟨(R Z2161 u46 46),(R Z7243 u40 40),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3528⟩,⟨⟨(R u7 Z342 7),(R Z5225 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6808 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2484,(R (R Z7479 u40 40) u44 44),Z2484,Z2484⟩,Z3759⟩,⟨⟨Z585,(R Z5402 u90 90),Z585,Z585⟩,⟨(R Z1604 u91 91),Z6906,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7739 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R Z4079 u78 78)⟩,⟨⟨Z780,(R Z5610 u106 106),Z780,Z780⟩,⟨(R Z1897 u53 53),Z7071,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3302 126),Z4462⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4955 u78 78) u91 91),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1116,Z6731,Z1116,Z1116⟩,⟨Z2310,(R Z7285 u40 40),Z2310,Z2310⟩,Z3593⟩,⟨⟨(R u65 Z418 65),(R Z5283 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z6833,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7559 u40 40),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3860⟩,⟨⟨Z621,(R (R (R Z5445 u91 91) u100 100) u107 107),Z621,Z621⟩,⟨Z1649,(R Z6941 u40 40),Z1649,Z1649⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7764 u28 28) u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4215 u106 106)⟩,⟨⟨(R Z810 u78 78),(R Z5691 u100 100),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1951,(R Z7102 u40 40),Z1951,Z1951⟩,Z3353,(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4768 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z918 20),(R Z6013 u44 44),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u7 Z1997 7),Z7155,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4992 u78 78) u100 100) u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),Z6757,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7372 u40 40),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3651⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5342 u90 90) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1497 u125 125),(R Z6865 u44 44),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u20 Z2686 20),Z7616,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3895⟩,⟨⟨(R u7 Z707 7),(R Z5511 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z6996 u28 28) u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z3119 u122 122),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4819,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z6493 u28 28),Z1023,Z1023⟩,⟨(R Z2080 u120 120),Z7194,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3470⟩,⟨⟨(R u71 Z328 71),(R Z5056 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1196,Z6785,Z1196,Z1196⟩,⟨(R Z2449 u107 107),Z7442,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3716⟩,⟨⟨Z547,(R Z5372 u90 90),Z547,Z547⟩,⟨Z1579,Z6890,Z1579,Z1579⟩,⟨(R u117 (R u115 Z2863 115) 117),Z7709,(R u117 (R u115 Z2863 115) 117),(R u117 (R u115 Z2863 115) 117)⟩,Z4019⟩,⟨⟨(R u71 Z746 71),(R Z5557 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7054,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3243,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4929 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),Z6714,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2210 u44 44),(R (R Z7252 u28 28) u40 40),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3563⟩,⟨⟨(R u71 Z364 71),Z5245,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),Z6812,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2488,Z7494,Z2488,Z2488⟩,Z3764⟩,⟨⟨Z589,(R (R Z5421 u91 91) u106 106),Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6919,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),(R Z7745 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4087 u78 78) u107 107)⟩,⟨⟨Z790,Z5631,Z790,Z790⟩,⟨(R u117 Z1903 117),(R Z7077 u40 40),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3319,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4964 u78 78) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),Z6737,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2320 u46 46),Z7296,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3606⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6841 u28 28),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7583 u40 40),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3864⟩,⟨⟨Z644,(R (R Z5454 u91 91) u106 106),Z644,Z644⟩,⟨Z1654,(R Z6954 u40 40),Z1654,Z1654⟩,⟨(R u57 Z3022 57),(R Z7777 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4247⟩,⟨⟨(R u1 Z825 1),(R Z5716 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1957,Z7120,Z1957,Z1957⟩,Z3375,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4787 u90 90) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u51 51),Z6059,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2013 71),(R Z7165 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3441⟩,⟨⟨(R u7 Z305 7),(R (R Z5002 u78 78) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z6761,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2407,Z7404,Z2407,Z2407⟩,Z3665⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5350 u90 90),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R (R Z6874 u40 40) u44 44),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7628 u44 44),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3919⟩,⟨⟨(R u7 Z716 7),(R (R Z5522 u100 100) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z7011 u40 40),Z1723,Z1723⟩,(R u62 Z3181 62),(R (R Z4324 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4857,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u53 53),(R Z6537 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2086 57),Z7200,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3501⟩,⟨⟨(R u71 Z332 71),(R Z5201 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1202 56),(R Z6789 u44 44),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2453 u107 107),(R (R Z7449 u28 28) u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3737⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5382 u90 90) u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1588,Z6894,Z1588,Z1588⟩,⟨(R u115 Z2868 115),(R (R Z7723 u40 40) u44 44),(R u115 Z2868 115),(R u115 Z2868 115)⟩,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨Z758,Z5571,Z758,Z758⟩,⟨Z1834,Z7060,Z1834,Z1834⟩,Z3257,Z4427⟩⟩,⟨⟨⟨Z141,(R (R (R Z4940 u78 78) u90 90) u100 100),Z141,Z141⟩,⟨Z1103,Z6719,Z1103,Z1103⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z7262,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,Z3569⟩,⟨⟨(R u71 Z368 71),(R Z5257 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6818,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2497,Z7515,Z2497,Z2497⟩,Z3826⟩,⟨⟨Z593,(R Z5429 u91 91),Z593,Z593⟩,⟨Z1633,(R Z6927 u40 40),Z1633,Z1633⟩,⟨(R u57 Z2947 57),(R Z7751 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4114 u78 78)⟩,⟨⟨Z802,(R Z5662 u100 100),Z802,Z802⟩,⟨Z1924,Z7084,Z1924,Z1924⟩,Z3328,(R Z4515 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4969 u78 78) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z6742,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2330,Z7301,Z2330,Z2330⟩,Z3615⟩,⟨⟨Z436,(R (R Z5319 u90 90) u91 91),Z436,Z436⟩,⟨Z1461,(R Z6846 u28 28),Z1461,Z1461⟩,⟨(R u115 Z2647 115),(R Z7591 u28 28),(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3874⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1658,Z6963,Z1658,Z1658⟩,⟨(R u121 Z3045 121),(R (R Z7808 u40 40) u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R Z5759 u106 106) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,Z7126,Z1965,Z1965⟩,Z3382,Z4623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4731,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z5773 u106 106),Z864,Z864⟩,⟨(R Z1976 u118 118),Z7143,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3390⟩,⟨⟨Z268,(R Z4978 u78 78),Z268,Z268⟩,⟨(R u7 Z1143 7),Z6748,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2344 u125 125),(R Z7322 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3620⟩,⟨⟨Z453,(R Z5329 u90 90),Z453,Z453⟩,⟨Z1473,(R Z6852 u44 44),Z1473,Z1473⟩,⟨(R u115 (R Z2662 u113 113) 115),(R Z7596 u28 28),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,Z3879⟩,⟨⟨Z663,(R (R Z5473 u91 91) u107 107),Z663,Z663⟩,⟨(R u1 Z1674 1),Z6969,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7825 u40 40),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4792 u90 90),Z35,Z35⟩,⟨(R u20 Z977 20),(R Z6213 u40 40),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2022 71),Z7181,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3449⟩,⟨⟨(R u71 Z319 71),(R (R Z5014 u78 78) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1183 20),(R Z6775 u44 44),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2426,Z7415,Z2426,Z2426⟩,Z3677⟩,⟨⟨Z518,(R (R Z5356 u90 90) u100 100),Z518,Z518⟩,⟨Z1560,(R Z6879 u44 44),Z1560,Z1560⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7689 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z3975 u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z5531 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7032 u44 44),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4887,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1067 117),(R Z6633 u40 40),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7222 u40 40),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3521⟩,⟨⟨(R u7 Z337 7),(R (R Z5212 u91 91) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6800,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7465,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z581,(R Z5395 u90 90),Z581,Z581⟩,⟨(R Z1601 u91 91),Z6899,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7734 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z774,(R Z5599 u107 107),Z774,Z774⟩,⟨Z1876,Z7066,Z1876,Z1876⟩,(R u126 Z3291 126),(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4950 u78 78) u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1110,(R Z6727 u44 44),Z1110,Z1110⟩,⟨(R (R Z2294 u100 100) u106 106),Z7275,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3579⟩,⟨⟨(R u1 Z392 1),(R Z5270 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z6830,Z1355,Z1355⟩,⟨Z2504,(R Z7529 u28 28),Z2504,Z2504⟩,Z3854⟩,⟨⟨Z599,(R Z5441 u91 91),Z599,Z599⟩,⟨Z1643,(R Z6936 u28 28),Z1643,Z1643⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z7760 u28 28) u40 40),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R Z4195 u91 91)⟩,⟨⟨(R Z807 u78 78),(R (R Z5679 u100 100) u107 107),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7097 u28 28),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z3341,(R (R Z4555 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4739 u78 78) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z909 114),(R Z5816 u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1993 7),Z7152,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3422⟩,⟨⟨Z289,(R Z4983 u78 78),Z289,Z289⟩,⟨(R u7 Z1149 7),Z6753,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2377 126),(R Z7355 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3644⟩,⟨⟨Z460,(R Z5339 u90 90),Z460,Z460⟩,⟨Z1487,(R Z6859 u44 44),Z1487,Z1487⟩,⟨(R u56 Z2683 56),Z7609,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3884⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5492 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6989,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3115,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4811 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z989 20),(R Z6329 u40 40),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7191,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3456⟩,⟨⟨(R u71 Z324 71),(R Z5034 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6782,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2435,Z7427,Z2435,Z2435⟩,Z3712⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z5365 u90 90),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1569,Z6887,Z1569,Z1569⟩,⟨(R u56 Z2834 56),(R Z7695 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4010 u106 106)⟩,⟨⟨(R u71 Z740 71),(R Z5544 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1787,Z7045,Z1787,Z1787⟩,(R Z3233 u64 64),(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4924 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z6685 u40 40),Z1079,Z1079⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7244 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3531⟩,⟨⟨(R u71 Z361 71),Z5233,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z6809,Z1235,Z1235⟩,⟨Z2485,(R Z7481 u40 40),Z2485,Z2485⟩,Z3760⟩,⟨⟨Z586,(R Z5417 u90 90),Z586,Z586⟩,⟨(R Z1605 u91 91),Z6909,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2936 57),(R Z7741 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z781,(R Z5615 u106 106),Z781,Z781⟩,⟨Z1899,(R Z7072 u28 28),Z1899,Z1899⟩,(R u126 Z3303 126),Z4467⟩⟩,⟨⟨⟨Z194,(R (R (R Z4956 u78 78) u91 91) u106 106),Z194,Z194⟩,⟨Z1119,Z6732,Z1119,Z1119⟩,⟨(R Z2316 u46 46),(R Z7288 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3594⟩,⟨⟨(R u65 Z421 65),(R Z5284 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z6834 u40 40),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7568 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3861⟩,⟨⟨Z625,(R (R Z5446 u91 91) u100 100),Z625,Z625⟩,⟨Z1650,(R Z6942 u44 44),Z1650,Z1650⟩,⟨Z3018,(R Z7766 u28 28),Z3018,Z3018⟩,(R Z4218 u107 107)⟩,⟨⟨Z811,(R Z5707 u100 100),Z811,Z811⟩,⟨Z1952,(R Z7103 u44 44),Z1952,Z1952⟩,Z3355,(R Z4587 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z919 20),(R Z6015 u44 44),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2007 71),(R Z7158 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3428⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4993 u78 78) u100 100) u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1165 71),Z6758,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2401,(R Z7378 u40 40),Z2401,Z2401⟩,Z3656⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5343 u90 90) u107 107),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1498 u125 125),Z6867,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u115 (R u114 Z2694 114) 115),(R (R Z7623 u40 40) u44 44),(R u115 (R u114 Z2694 114) 115),(R u115 (R u114 Z2694 114) 115)⟩,(R Z3899 u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z5512 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z6999 u28 28),Z1712,Z1712⟩,(R u62 (R u57 Z3125 57) 62),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1024,(R Z6495 u28 28),Z1024,Z1024⟩,⟨(R (R Z2081 u100 100) u120 120),Z7195,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3471⟩,⟨⟨(R u71 Z329 71),(R (R Z5196 u90 90) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),Z6786,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2450 u107 107),(R Z7445 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3719⟩,⟨⟨Z548,(R (R Z5375 u90 90) u106 106),Z548,Z548⟩,⟨Z1581,(R Z6891 u28 28),Z1581,Z1581⟩,⟨(R u117 (R u115 Z2864 115) 117),(R Z7713 u40 40),(R u117 (R u115 Z2864 115) 117),(R u117 (R u115 Z2864 115) 117)⟩,Z4023⟩,⟨⟨(R u71 Z748 71),(R Z5558 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,Z7055,Z1821,Z1821⟩,Z3245,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4935 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),Z6715,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2212 u44 44),(R (R Z7253 u28 28) u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3564⟩,⟨⟨(R u71 Z365 71),(R (R Z5248 u100 100) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z6813 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2489,(R Z7496 u40 40),Z2489,Z2489⟩,Z3822⟩,⟨⟨Z590,(R (R Z5422 u91 91) u107 107),Z590,Z590⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6922 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),(R Z7746 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4091 u78 78)⟩,⟨⟨Z791,Z5636,Z791,Z791⟩,⟨(R u117 Z1905 117),(R Z7078 u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3321,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4965 u78 78) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),(R Z6738 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2321,(R Z7297 u28 28),Z2321,Z2321⟩,Z3611⟩,⟨⟨(R u65 Z428 65),(R (R Z5316 u90 90) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z6843 u28 28) u40 40),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u115 Z2644 115),(R Z7588 u28 28),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3866⟩,⟨⟨(R Z646 u78 78),(R Z5456 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1655,Z6957,Z1655,Z1655⟩,⟨(R u57 Z3030 57),(R Z7798 u40 40),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R u1 Z827 1),(R Z5723 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1959,Z7121,Z1959,Z1959⟩,Z3376,(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4788 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z6075,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R Z7168 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3443⟩,⟨⟨(R u7 Z306 7),(R (R Z5003 u78 78) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z6764,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2413,(R Z7406 u40 40),Z2413,Z2413⟩,Z3666⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5351 u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1553,(R Z6875 u40 40),Z1553,Z1553⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7647 u28 28) u40 40),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3923⟩,⟨⟨(R u7 Z719 7),(R (R Z5523 u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z7017 u40 40),Z1734,Z1734⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4331 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4866 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R Z6539 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2089 57),(R Z7205 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3503⟩,⟨⟨(R u71 Z333 71),(R Z5206 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z6790,Z1210,Z1210⟩,⟨Z2454,(R Z7451 u28 28),Z2454,Z2454⟩,Z3739⟩,⟨⟨Z576,(R (R Z5383 u90 90) u107 107),Z576,Z576⟩,⟨Z1589,Z6895,Z1589,Z1589⟩,⟨(R u115 Z2869 115),(R Z7725 u40 40),(R u115 Z2869 115),(R u115 Z2869 115)⟩,(R (R Z4059 u78 78) u90 90)⟩,⟨⟨Z762,Z5586,Z762,Z762⟩,⟨(R (R Z1839 u40 40) u44 44),Z7061,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R Z3258 u125 125),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4941 u78 78) u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1104,Z6720,Z1104,Z1104⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z7266,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,Z3570⟩,⟨⟨(R u71 Z369 71),(R Z5258 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6823,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2498,(R Z7517 u40 40),Z2498,Z2498⟩,Z3827⟩,⟨⟨Z594,(R (R Z5431 u91 91) u100 100),Z594,Z594⟩,⟨Z1637,(R Z6928 u44 44),Z1637,Z1637⟩,⟨(R u57 Z2948 57),(R Z7752 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4115 u78 78)⟩,⟨⟨Z803,(R (R (R Z5663 u100 100) u106 106) u107 107),Z803,Z803⟩,⟨Z1931,(R Z7090 u40 40),Z1931,Z1931⟩,Z3333,(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4970 u78 78) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6743 u40 40),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2332,(R Z7302 u40 40),Z2332,Z2332⟩,Z3616⟩,⟨⟨Z440,(R (R Z5320 u90 90) u91 91),Z440,Z440⟩,⟨(R Z1469 u30 30),Z6848,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u115 Z2648 115),(R (R Z7592 u28 28) u40 40),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3875⟩,⟨⟨Z651,(R (R Z5465 u91 91) u106 106),Z651,Z651⟩,⟨Z1659,Z6964,Z1659,Z1659⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7809 u40 40),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5761 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,(R Z7130 u28 28),Z1968,Z1968⟩,Z3384,Z4643⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24227 ok24227)
