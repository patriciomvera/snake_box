import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25653 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 918820093004709916) (lf 286725) (lf 286725)) (node (lf 11363716796102272647188) (lf 1008906379203444790) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7181475939) (lf 666607513789169672) (lf 7181475939) (lf 7181475939)) (node (lf 3277139) (lf 7969885249331675054128) (lf 3277139) (lf 3277139))) (node (node (lf 112711552835717) (lf 12885426216) (lf 112711552835717) (lf 112711552835717)) (node (lf 141300197695665) (lf 125357211287616) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047028777) (lf 8560289124092278980616) (lf 7047028777) (lf 7047028777)) (lf 1035913685531148316)) (node (node (lf 102264984453258) (lf 864785693569187884) (lf 102264984453258) (lf 102264984453258)) (node (lf 4899528713) (lf 16643981398) (lf 4899528713) (lf 4899528713)) (node (lf 958565) (lf 6493992586751244533782) (lf 958565) (lf 958565)) (lf 102263910219834)) (node (node (lf 1324114369164140578) (lf 109957203165236) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12470404365078690807826) (lf 1130534358420930582) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3178765) (lf 747687700915863588) (lf 3178765) (lf 3178765)) (lf 774704900767809564))) (node (node (node (lf 1597579) (lf 123155772080156) (lf 1597579) (lf 1597579)) (node (lf 135802505322647) (lf 8265060181606887161914) (lf 135802505322647) (lf 135802505322647)) (node (lf 107598678076773038304280612) (lf 8781343808202534502408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391845) (lf 1044946176573243466) (lf 3391845) (lf 3391845))) (node (node (lf 1543675923) (lf 6040502312) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 13422477384) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 7010456379322219577356) (lf 1941613) (lf 1941613)) (lf 123154362794024)) (node (node (lf 103364630315148) (lf 9150503889449974857772) (lf 103364630315148) (lf 103364630315148)) (node (lf 128107668906121) (lf 125359358771296) (lf 128107668906121) (lf 128107668906121)) (node (lf 1693419988264583256) (lf 7305766419586253045782) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1035937874518523976)) (node (node (lf 10920940892388331929636) (lf 136347495612468) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 103367511432038939215151126) (lf 138001460477984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 8781442902787499622436) (lf 3309863) (lf 3309863)) (lf 7379472334386467536924))) (node (node (node (lf 10000343173) (lf 11543085096) (lf 10000343173) (lf 10000343173)) (node (lf 9224227824150620029082) (lf 125356808634426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029942616103) (lf 7453232278088559411208) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539313) (lf 8560289157077627813956) (lf 3539313) (lf 3539313))) (node (node (lf 1243008891726479364) (lf 1117018059967332392) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 125907840311491) (lf 1008918473160179788) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958118) (lf 1044936278015803404) (lf 1958118) (lf 1958118)) (lf 1026915282369413164)) (node (node (lf 2886000675) (lf 1026915280154820652) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 1130485978969063432) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007675) (lf 6494001596149522546714) (lf 1007675) (lf 1007675)) (lf 1106006)) (node (node (lf 97318390243469) (lf 16643981364) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272265) (lf 138000520839210) (lf 15101272265) (lf 15101272265)) (node (lf 3522869) (lf 891813892429758502) (lf 3522869) (lf 3522869)) (lf 1116978477548339228))) (node (node (node (lf 1188989886728839172) (lf 1026920777309929512) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105565935583414) (lf 918839884214009920) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870067985174806694) (lf 972878683709308936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375485)) (node (node (lf 14563844233) (lf 11543150636) (lf 14563844233) (lf 14563844233)) (node (lf 1468229558448218178) (lf 1035940071595622476) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 811091) (lf 7969786154746709934100) (lf 811091) (lf 811091)) (lf 1105972)) (node (node (lf 55528894341157) (lf 102260621656116) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 137998104789004) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 891809487940616224) (lf 3162371) (lf 3162371)) (lf 15033524320)) (node (node (lf 11879678096) (lf 918834385313693750) (lf 11879678096) (lf 11879678096)) (node (lf 1835231) (lf 118759604789336) (lf 1835231) (lf 1835231)) (node (lf 3342661) (lf 8560289140584953397286) (lf 3342661) (lf 3342661)) (lf 864776896402423836)))) (node (node (node (node (lf 1161964990027153412) (lf 85769021210652) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 65425170161687) (lf 125356540198966) (lf 65425170161687) (lf 65425170161687)) (node (lf 6913024067) (lf 5682272789415183171592) (lf 6913024067) (lf 6913024067)) (node (lf 3227993) (lf 972881985465417790) (lf 3227993) (lf 3227993))) (node (node (lf 7527046280383705464964) (lf 1026930672914726952) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1153027620231151792) (lf 12885770304) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 136904835915977) (lf 666609713483513868) (lf 136904835915977) (lf 136904835915977)) (lf 10470121500)) (node (node (lf 15944730714125) (lf 900814489246040108) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899512329) (lf 1117015860944044122) (lf 4899512329) (lf 4899512329)) (node (lf 8121147479) (lf 7305658333195195957270) (lf 8121147479) (lf 8121147479)) (lf 102263910383674)) (node (node (lf 1035927981061849222) (lf 13422362676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161584277) (lf 84670247419930) (lf 14161584277) (lf 14161584277)) (node (lf 3326221) (lf 7231871364596804927524) (lf 3326221) (lf 3326221)) (lf 864776894657396764))) (node (node (node (lf 7158066364012550996100) (lf 125354795368476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653868811560468630) (lf 112162668904506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425509) (lf 6125057697579801018376) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359079) (lf 1044957171689521246) (lf 3359079) (lf 3359079))) (node (node (lf 1812127763) (lf 704552) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 8412724213885960978504) (lf 15235375299) (lf 15235375299)) (node (lf 7315742765) (lf 909804095509102604) (lf 7315742765) (lf 7315742765)) (lf 9329000488)) (node (node (lf 778273) (lf 1026915279752052780) (lf 778273) (lf 778273)) (node (lf 8560262138234951729288) (lf 136354475212896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303956185305) (lf 7969885235038023893014) (lf 141303956185305) (lf 141303956185305)) (lf 1117002668079775816)) (node (node (lf 1342130966025822242) (lf 136347495645236) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 66526426882121) (lf 138004682096672) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162411) (lf 7969885242734605287460) (lf 3162411) (lf 3162411)) (lf 8264916049926136627228))) (node (node (node (lf 11074117765) (lf 109955995041832) (lf 11074117765) (lf 11074117765)) (node (lf 12953559227) (lf 136351925076026) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798918) (lf 101164196904968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473779) (lf 8560262136579375169606) (lf 3473779) (lf 3473779))) (node (node (lf 1286293) (lf 868392) (lf 1286293) (lf 1286293)) (node (lf 15369576645) (lf 1008918473160212556) (lf 15369576645) (lf 15369576645)) (node (lf 16040902862) (lf 6493929535256949604372) (lf 16040902862) (lf 16040902862)) (lf 100064618266676)) (node (node (lf 12013854883) (lf 11543593004) (lf 12013854883) (lf 12013854883)) (node (lf 5167996941) (lf 747672312786239496) (lf 5167996941) (lf 5167996941)) (node (lf 1711434936395595868) (lf 792718200034115610) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 136348502523994)) (node (node (lf 1062946280693858444) (lf 8412553067204515938358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 104576584825608357357961290) (lf 138003608223786) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391803) (lf 1044936279760633894) (lf 3391803) (lf 3391803)) (lf 8264961085922410414108))) (node (node (node (lf 1269899) (lf 12214255656) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 1026926274868330560) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 7305766411889671651336) (lf 57731273498665) (lf 57731273498665)) (lf 3473789)) (node (node (lf 118757323341960) (lf 8264961094718503436332) (lf 118757323341960) (lf 118757323341960)) (node (lf 127007486189767) (lf 136353133035596) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056439) (lf 7969885233938512265236) (lf 2056439) (lf 2056439)) (lf 900819990092513334)) (node (node (lf 125905692565667) (lf 12482723892) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714439) (lf 137998641659924) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 972881979022753824) (lf 3260675) (lf 3260675)) (lf 1117018061242564708)) (node (node (lf 3691421747) (lf 918834386655871030) (lf 3691421747) (lf 3691421747)) (node (lf 6510338137) (lf 138003608961118) (lf 6510338137) (lf 6510338137)) (node (lf 3260743) (lf 127555697705002) (lf 3260743) (lf 3260743)) (lf 105563585773596)))) (node (node (node (node (lf 1335429) (lf 1035913683048022044) (lf 1335429) (lf 1335429)) (node (lf 105015777091751) (lf 864793390150582330) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 972885284000301124) (lf 3359067) (lf 3359067))) (node (node (lf 1187975) (lf 112155958018088) (lf 1187975) (lf 1187975)) (node (lf 4765294659) (lf 8265060189303468556360) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542600) (lf 5682272791614206427148) (lf 128108541542600) (lf 128108541542600)) (lf 100064618266664)) (node (node (lf 51129505521677) (lf 8486403088396713525292) (lf 51129505521677) (lf 51129505521677)) (node (lf 119310502125765) (lf 15301640282) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986667575) (lf 7305703369191469744150) (lf 7986667575) (lf 7986667575)) (lf 105562176667712)) (node (node (lf 57727112241189) (lf 1026932871938015284) (lf 57727112241189) (lf 57727112241189)) (node (lf 118761350267028) (lf 1130507970409906202) (lf 118761350267028) (lf 118761350267028)) (node (lf 3326229) (lf 828759099465662500) (lf 3326229) (lf 3326229)) (lf 1008892084880736284))) (node (node (node (lf 4630585349) (lf 94561490010152) (lf 4630585349) (lf 4630585349)) (node (lf 16711688377) (lf 1008908577555562554) (lf 16711688377) (lf 16711688377)) (node (lf 130307497435301) (lf 7010501413119470108680) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391851) (lf 8560181067388035842110) (lf 3391851) (lf 3391851))) (node (node (lf 14161191059) (lf 136347495645224) (lf 14161191059) (lf 14161191059)) (node (lf 55530505183301) (lf 1026930673317609544) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693645) (lf 828752500785184780) (lf 7315693645) (lf 7315693645)) (lf 1138728)) (node (node (lf 516119) (lf 1008900880974168108) (lf 516119) (lf 516119)) (node (lf 58829979623499) (lf 1117018059967381604) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153058410315186392) (lf 8560262110191096102934) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1035940073810214988)) (node (node (lf 26941055131685) (lf 1117015860944044084) (lf 26941055131685) (lf 26941055131685)) (node (lf 1549304248956297288) (lf 137999849701414) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3391789) (lf 1044926379994726438) (lf 3391789) (lf 3391789)) (lf 837755296490618908))) (node (node (node (lf 13221798021) (lf 123151745187880) (lf 13221798021) (lf 13221798021)) (node (lf 12953559197) (lf 8412616123096857378880) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777063) (lf 828759097586614280) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408249) (lf 8191327257303536304202) (lf 3408249) (lf 3408249))) (node (node (lf 12282159251) (lf 864785690750517292) (lf 12282159251) (lf 12282159251)) (node (lf 13758931077) (lf 13690945612) (lf 13758931077) (lf 13758931077)) (node (lf 892977) (lf 7010456383720266088468) (lf 892977) (lf 892977)) (lf 109960223064116)) (node (node (lf 55528894275619) (lf 900819985864507444) (lf 55528894275619) (lf 55528894275619)) (node (lf 6241755149) (lf 891787500862357512) (lf 6241755149) (lf 6241755149)) (node (lf 2105581) (lf 8191327230915257237530) (lf 2105581) (lf 2105581)) (lf 1026943869403299936)) (node (node (lf 1450033) (lf 8412580088802280210486) (lf 1450033) (lf 1450033)) (node (lf 6241869901) (lf 1130512369932877872) (lf 6241869901) (lf 6241869901)) (node (lf 3440961) (lf 8560145025396877279270) (lf 3440961) (lf 3440961)) (lf 7379535384781250838556))) (node (node (node (lf 1206988891270258692) (lf 12482723880) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1441187619047604256) (lf 105560230543424) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121032805) (lf 7453376393276635529224) (lf 8121032805) (lf 8121032805)) (lf 85771235426332)) (node (node (lf 118759605043336) (lf 100067101294636) (lf 118759605043336) (lf 118759605043336)) (node (lf 1035941177416278150) (lf 1026943867054456918) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056419) (lf 6051225692985136201750) (lf 2056419) (lf 2056419)) (lf 1026920779659116598)) (node (node (lf 1026915284114751620) (lf 105559156588596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 794701) (lf 1130494776001740822) (lf 794701) (lf 794701)) (node (lf 3449251) (lf 1071964470836232224) (lf 3449251) (lf 3449251)) (lf 1117019160754192486)) (node (node (lf 12550856883) (lf 1008906378532274230) (lf 12550856883) (lf 12550856883)) (node (lf 6510288929) (lf 1130525565012131902) (lf 6510288929) (lf 6510288929)) (node (lf 3195211) (lf 891813893100847152) (lf 3195211) (lf 3195211)) (lf 8486403079600620503068)))) (node (node (node (node (lf 1335431) (lf 8412724189696705167388) (lf 1335431) (lf 1335431)) (node (lf 105015642841239) (lf 8486403096093294919738) (lf 105015642841239) (lf 105015642841239)) (node (lf 57731139264549) (lf 6125012661583527231496) (lf 57731139264549) (lf 57731139264549)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 113259362467974) (lf 1035940071326973992) (lf 113259362467974) (lf 113259362467974)) (node (lf 13356277955) (lf 9150503904843137646664) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801067) (lf 6051225687487578062860) (lf 61030076801067) (lf 61030076801067)) (lf 112159246352424)) (node (node (lf 86321998758028) (lf 918828888023990316) (lf 86321998758028) (lf 86321998758028)) (node (lf 128106595147913) (lf 868442) (lf 128106595147913) (lf 128106595147913)) (node (lf 136356019617974) (lf 8781442895090918227990) (lf 136356019617974) (lf 136356019617974)) (lf 12886040640)) (node (node (lf 26940786647049) (lf 13690830900) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232775720983) (lf 1130534358689366042) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195173) (lf 7453277329477995986980) (lf 3195173) (lf 3195173)) (lf 1116978477548240924))) (node (node (node (lf 2483200005) (lf 1008900880973791272) (lf 2483200005) (lf 2483200005)) (node (lf 11585104751532957909034) (lf 1008908578226700346) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1062975421309026468) (lf 6494001586253917896712) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375473) (lf 7969885260326791331908) (lf 3375473) (lf 3375473))) (node (node (lf 12013756563) (lf 1117015860944044072) (lf 12013756563) (lf 12013756563)) (node (lf 112713432342723) (lf 1117002666804592712) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676909) (lf 828759097855049740) (lf 15906676909) (lf 15906676909)) (lf 900814492802809900)) (node (node (lf 1297089473536073756) (lf 8412724198492798189612) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 927853687049044106) (lf 136354877866086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153058409375531192) (lf 855768595756744730) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 125353386082390)) (node (node (lf 59926672416805) (lf 15301640244) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711885001) (lf 138001058676774) (lf 16711885001) (lf 16711885001)) (node (lf 3375413) (lf 7305703377987562766374) (lf 3375413) (lf 3375413)) (lf 85767678754844))) (node (node (node (lf 1630343) (lf 900819985864507432) (lf 1630343) (lf 1630343)) (node (lf 4362592315) (lf 918839882871832640) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394278) (lf 8560081958509419560968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506553)) (node (node (lf 12416376969) (lf 1008900880973856812) (lf 12416376969) (lf 12416376969)) (node (lf 1630279) (lf 123158993305676) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 6493992585651732906004) (lf 974947) (lf 974947)) (lf 126452897726516)) (node (node (lf 29139809902597) (lf 1008906378532012084) (lf 29139809902597) (lf 29139809902597)) (node (lf 112713499443340) (lf 1130531058946473992) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249018081) (lf 999889283538255904) (lf 17249018081) (lf 17249018081)) (lf 123154631311456)) (node (node (lf 4362477609) (lf 8265042165009354391606) (lf 4362477609) (lf 4362477609)) (node (lf 6241755165) (lf 1071953476190060592) (lf 6241755165) (lf 6241755165)) (node (lf 3178821) (lf 8191246172719034187814) (lf 3178821) (lf 3178821)) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 1008911876090232872) (lf 112710479126669) (lf 112710479126669)) (node (lf 106115691389105) (lf 1008911876761583680) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500738601) (lf 8781541966586139164680) (lf 66527500738601) (lf 66527500738601)) (lf 837755301926486044)) (node (node (lf 102814874558611) (lf 864785692227010604) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933166964805) (lf 125351439925334) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859763) (lf 792716001010778134) (lf 1859763) (lf 1859763)) (lf 1116992772475125814)) (node (node (lf 56628540153895) (lf 1116998268757737524) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 1130507970141470742) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 972888576092618784) (lf 3211529) (lf 3211529)) (lf 1106026)) (node (node (lf 12550824083) (lf 1026920777310224438) (lf 12550824083) (lf 12550824083)) (node (lf 17181712606) (lf 630578717441228808) (lf 17181712606) (lf 17181712606)) (node (lf 3490125) (lf 1044936280431722544) (lf 3490125) (lf 3490125)) (lf 918820091930968092))))) (node (node (node (node (node (lf 548869) (lf 112160655638556) (lf 548869) (lf 548869)) (node (lf 1387172460461588500) (lf 123157516910646) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6778806339) (lf 7231790284410349322248) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 8191327243009885143088) (lf 3359063) (lf 3359063))) (node (node (lf 112711552966797) (lf 918844280247222312) (lf 112711552966797) (lf 112711552966797)) (node (lf 869299194305118384) (lf 1035933474525855808) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500509225) (lf 5534689831825006821388) (lf 66527500509225) (lf 66527500509225)) (lf 85771235967004)) (node (node (lf 1286173) (lf 9150449846254446313516) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 1026943867054456922) (lf 48933166964745) (lf 48933166964745)) (node (lf 958517) (lf 6494001593950499291158) (lf 958517) (lf 958517)) (lf 102263910252602)) (node (node (lf 127005875298467) (lf 1008916274136809524) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728707) (lf 137999044313114) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 6494001601647080685604) (lf 3195149) (lf 3195149)) (lf 85765396955164))) (node (node (node (lf 1335443) (lf 8486529180390187106332) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925158) (lf 8412634134196832010298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678058756990325784612) (lf 738665108095631368) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424613) (lf 999917876880851032) (lf 3424613) (lf 3424613))) (node (node (lf 1812111379) (lf 123151745466408) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 1008916274136957000) (lf 14161600707) (lf 14161600707)) (node (lf 893035) (lf 76968632778764) (lf 893035) (lf 893035)) (lf 125353386082344)) (node (node (lf 270363) (lf 112161729380396) (lf 270363) (lf 270363)) (node (lf 1044953874296258756) (lf 126458870415456) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1693419988130267224) (lf 7969849206241004863510) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1035937874786959432)) (node (node (lf 10920940892388331913224) (lf 704564) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1777753) (lf 138001997414432) (lf 1777753) (lf 1777753)) (node (lf 3408169) (lf 972878685588357156) (lf 3408169) (lf 3408169)) (lf 7527046286976412385308))) (node (node (node (lf 11074084997) (lf 100059182432296) (lf 11074084997) (lf 11074084997)) (node (lf 1126004373065261210) (lf 1035930175990972474) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 57731273252903) (lf 8560036922513145774088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359091) (lf 8781695121958818873412) (lf 3359091) (lf 3359091))) (node (node (lf 1220755) (lf 15301640232) (lf 1220755) (lf 1220755)) (node (lf 15369543875) (lf 1026932871938097228) (lf 15369543875) (lf 15369543875)) (node (lf 16040902862) (lf 8560262104693537964044) (lf 16040902862) (lf 16040902862)) (lf 94567328989228)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 2056379) (lf 828753601236353050) (lf 2056379) (lf 2056379)) (lf 1138774)) (node (node (lf 130304007577765) (lf 7527109351664846848054) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711950553) (lf 16845832234) (lf 16711950553) (lf 16711950553)) (node (lf 3359031) (lf 909828290939273254) (lf 3359031) (lf 3359031)) (lf 10469408796))) (node (node (node (lf 145140367032329) (lf 1035927976698888232) (lf 145140367032329) (lf 145140367032329)) (node (lf 12886466746) (lf 9150503900445091135552) (lf 12886466746) (lf 12886466746)) (node (lf 1908841) (lf 999900281473581064) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 14564139157) (lf 6863008545114027376684) (lf 14564139157) (lf 14564139157)) (node (lf 1468229559387750471) (lf 126457528238156) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 811059) (lf 891813891221798932) (lf 811059) (lf 811059)) (lf 1138740)) (node (node (lf 55528894275589) (lf 1008908577555300404) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966972619) (lf 137998104870924) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 1044931877552914464) (lf 3187075) (lf 3187075)) (lf 1035953267681312868)) (node (node (lf 105564995944592) (lf 918834385582129206) (lf 105564995944592) (lf 105564995944592)) (node (lf 15034212558) (lf 118759604838488) (lf 15034212558) (lf 15034212558)) (node (lf 3162439) (lf 8781650069469870669862) (lf 3162439) (lf 3162439)) (lf 8265006121918684200988)))) (node (node (node (node (lf 1106053) (lf 10469687324) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459523) (lf 6124994647185017716744) (lf 7181459523) (lf 7181459523)) (node (lf 3277145) (lf 999903583229689918) (lf 3277145) (lf 3277145))) (node (node (lf 7527046286980976582794) (lf 1035937872303685672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1153027620231119024) (lf 136352327729216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835899593) (lf 828743704692031500) (lf 136904835899593) (lf 136904835899593)) (lf 94567328481320)) (node (node (lf 51129237069845) (lf 900814489514475564) (lf 51129237069845) (lf 51129237069845)) (node (lf 7047159881) (lf 15033172058) (lf 7047159881) (lf 7047159881)) (node (lf 8121147447) (lf 7969741119849947774998) (lf 8121147447) (lf 8121147447)) (lf 1116994971498381370)) (node (node (lf 126456052375686) (lf 112155958018100) (lf 126456052375686) (lf 126456052375686)) (node (lf 14564237461) (lf 137999044395034) (lf 14564237461) (lf 14564237461)) (node (lf 3195157) (lf 7305658340891777351716) (lf 3195157) (lf 3195157)) (lf 918820090991149084))) (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (node (lf 12953526455) (lf 102260621885498) (lf 12953526455) (lf 12953526455)) (node (lf 130307497681093) (lf 738665108498317320) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408231) (lf 1071984267011932264) (lf 3408231) (lf 3408231))) (node (node (lf 10134659219) (lf 123151745499176) (lf 10134659219) (lf 10134659219)) (node (lf 8338874188302428700867) (lf 1008916274808094792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893029) (lf 999876089398689804) (lf 893029) (lf 893029)) (lf 136348502523944)) (node (node (lf 221207) (lf 94565114232876) (lf 221207) (lf 221207)) (node (lf 1044953874296258696) (lf 1035953265735155812) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303956185273) (lf 8560181045397803286550) (lf 141303956185273) (lf 141303956185273)) (lf 13422878792)) (node (node (lf 1342130966965354539) (lf 737332) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 66526963769417) (lf 1130494776941264932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 8191327236412815376420) (lf 3195179) (lf 3195179)) (lf 8412490002516081475612))) (node (node (node (lf 13221601413) (lf 112155286732840) (lf 13221601413) (lf 13221601413)) (node (lf 12685107373) (lf 7527172407557188288576) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 855758700152176648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506547) (lf 8781623065464292442182) (lf 3506547) (lf 3506547))) (node (node (lf 1220741) (lf 16643981352) (lf 1220741) (lf 1220741)) (node (lf 13490495621) (lf 1026932871938129996) (lf 13490495621) (lf 13490495621)) (node (lf 909417) (lf 7305586274501646270484) (lf 909417) (lf 909417)) (lf 100064886702132)) (node (node (lf 15235080355) (lf 136350985551916) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1130500272620437512) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105595) (lf 101165404864538) (lf 2105595) (lf 2105595)) (lf 136348770959450)) (node (node (lf 1062952877965025420) (lf 837769593363054646) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 104576584825608357357961242) (lf 101166881923120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935)) (lf 8412535038512355262492))) (node (node (node (lf 1663115) (lf 102260621656104) (lf 1663115) (lf 1663115)) (node (lf 35738356162593) (lf 12885606464) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032807) (lf 7305793433487435923464) (lf 8121032807) (lf 8121032807)) (lf 3506557)) (node (node (lf 118759605059732) (lf 8412535047308448284716) (lf 118759605059732) (lf 118759605059732)) (node (lf 927851487757353094) (lf 125351037190230) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023651) (lf 8560181044298291658772) (lf 2023651) (lf 2023651)) (lf 100064618528822)) (node (node (lf 125905692565637) (lf 900825483422728244) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040845519) (lf 1130488178931875862) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 999903577189629984) (lf 3318163) (lf 3318163)) (lf 15301927012)) (node (node (lf 3959857203) (lf 9150503894947532996662) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018337) (lf 138004280049768) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 1044942872669356074) (lf 3293511) (lf 3293511)) (lf 7527172387765978988572)))) (node (node (node (node (lf 1597573) (lf 85769021243420) (lf 1597573) (lf 1597573)) (node (lf 105015777091735) (lf 7527172404258653405242) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 7969669054559328321544) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 999906881764573252) (lf 3391835) (lf 3391835))) (node (node (lf 1695889) (lf 112156226453544) (lf 1695889) (lf 1695889)) (node (lf 5033730115) (lf 8412634141893413404744) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093896) (lf 675616912067182604) (lf 136355080093896) (lf 136355080093896)) (lf 102263909990440)) (node (node (lf 51129237020685) (lf 900814490588217388) (lf 51129237020685) (lf 51129237020685)) (node (lf 128106595147973) (lf 126450951569498) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712130791) (lf 7453277321781414592534) (lf 16712130791) (lf 16712130791)) (lf 1035933476472012864)) (node (node (lf 26940786663433) (lf 1035940071326974004) (lf 26940786663433) (lf 26940786663433)) (node (lf 14094467220) (lf 1130512368456482842) (lf 14094467220) (lf 14094467220)) (node (lf 3522845) (lf 7010555471708161441828) (lf 3522845) (lf 3522845)) (lf 1026906483658653724))) (node (node (node (lf 1409392645) (lf 819749693805658152) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 102261695660090) (lf 136352328261814) (lf 136352328261814)) (node (lf 1062977070778040516) (lf 7305649318299359805448) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3441003) (lf 8781541996272953114686) (lf 3441003) (lf 3441003))) (node (node (lf 10403111059) (lf 737320) (lf 10403111059) (lf 10403111059)) (node (lf 11953832472922519257092) (lf 9150611991234194735176) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693613) (lf 7453223273088327909388) (lf 7315693613) (lf 7315693613)) (lf 94567328546860)) (node (node (lf 778263) (lf 94565114265644) (lf 778263) (lf 778263)) (node (lf 1486246156249423938) (lf 15301689444) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1153058410315186360) (lf 8781623039076013375510) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 112159515033676)) (node (node (lf 26941055131661) (lf 15033172020) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272265) (lf 1130500274633703462) (lf 15101272265) (lf 15101272265)) (node (lf 3440941) (lf 1071947978161602598) (lf 3440941) (lf 3440941)) (lf 864776894657495068))) (node (node (node (lf 1122439) (lf 125351036878888) (lf 1122439) (lf 1122439)) (node (lf 12684992669) (lf 8486403099391829803072) (lf 12684992669) (lf 12684992669)) (node (lf 128108608413863) (lf 7010555456314998652936) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424633) (lf 8560262138778398425162) (lf 3424633) (lf 3424633))) (node (node (lf 100065692762246) (lf 918828887084269612) (lf 100065692762246) (lf 100065692762246)) (node (lf 125907840311429) (lf 8412724216084984234060) (lf 125907840311429) (lf 125907840311429)) (node (lf 860209) (lf 81366679289876) (lf 860209) (lf 860209)) (lf 9060401204)) (node (node (lf 29140078370853) (lf 918834384642424884) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939107644646129676) (lf 1130512367248523272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105533) (lf 792723697592205344) (lf 2105533) (lf 2105533)) (lf 1035951068658057312)) (node (node (lf 35737416605737) (lf 105565330604086) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869853) (lf 1130514568956166192) (lf 6241869853) (lf 6241869853)) (node (lf 3473729) (lf 8781505954281794551846) (lf 3473729) (lf 3473729)) (lf 7527109337371195686940))) (node (node (node (lf 1207006483456303108) (lf 918839882200645672) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 175926222913568) (lf 1116998268757950528) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047258185) (lf 7969885227341442498568) (lf 7047258185) (lf 7047258185)) (lf 774704907143184412)) (node (node (lf 1269787) (lf 7527109346167288709164) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 123152416637014) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056403) (lf 6125012669280108625942) (lf 2056403) (lf 2056403)) (lf 1026920779927552054)) (node (node (lf 125355399856260) (lf 1008911876090232884) (lf 125355399856260) (lf 125355399856260)) (node (lf 794697) (lf 137998775959574) (lf 794697) (lf 794697)) (node (lf 3482023) (lf 972886377069330464) (lf 3482023) (lf 3482023)) (lf 15436144742)) (node (node (lf 12282388643) (lf 1026920777310191670) (lf 12282388643) (lf 12282388643)) (node (lf 12986944728738600517664) (lf 1130525565549002822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244363) (lf 909828291610361904) (lf 3244363) (lf 3244363)) (lf 900805694495195164)))) (node (node (node (node (lf 1597575) (lf 8486511165991677591580) (lf 1597575) (lf 1597575)) (node (lf 100617327796375) (lf 109963645616186) (lf 100617327796375) (lf 100617327796375)) (node (lf 59930162520101) (lf 6493947543058389352456) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490145) (lf 1044943977549987910) (lf 3490145) (lf 3490145))) (node (node (lf 9731940489) (lf 112157300195368) (lf 9731940489) (lf 9731940489)) (node (lf 13624713411) (lf 112163608428616) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 6125012663782550487052) (lf 61030076604459) (lf 61030076604459)) (lf 9060401192)) (node (node (lf 103364630364308) (lf 8265060173910305767468) (lf 103364630364308) (lf 103364630364308)) (node (lf 128107668906181) (lf 16643981402) (lf 128107668906181) (lf 128107668906181)) (node (lf 2039929) (lf 891813891356016662) (lf 2039929) (lf 2039929)) (lf 109960223178824)) (node (node (lf 57727649128485) (lf 6040502324) (lf 57727649128485) (lf 57727649128485)) (node (lf 48934106488855) (lf 16844668960) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260709) (lf 7969786163542802956324) (lf 3260709) (lf 3260709)) (lf 10469310492))) (node (node (node (lf 4630683653) (lf 1026915279751708712) (lf 4630683653) (lf 4630683653)) (node (lf 11585104751532957909018) (lf 123157785346106) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1062977070777794724) (lf 828753600028393480) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3408241) (lf 8560199085085080240196) (lf 3408241) (lf 3408241))) (node (node (lf 14161240211) (lf 15033172008) (lf 14161240211) (lf 14161240211)) (node (lf 13490495683) (lf 13422641224) (lf 13490495683) (lf 13490495683)) (node (lf 15906480301) (lf 882806691430170636) (lf 15906480301) (lf 15906480301)) (lf 918828891312324652)) (node (node (lf 1335331) (lf 1008900881645305900) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 16643981418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056315) (lf 6125057707475405668378) (lf 2056315) (lf 2056315)) (lf 125353654517846)) (node (node (lf 11068532859376786292772) (lf 15435874356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777865) (lf 1130507971215212582) (lf 1777865) (lf 1777865)) (node (lf 3391797) (lf 8560081975002093977638) (lf 3391797) (lf 3391797)) (lf 85767947190300))) (node (node (node (lf 1122313) (lf 918834384642424872) (lf 1122313) (lf 1122313)) (node (lf 4362592311) (lf 918839883140268096) (lf 4362592311) (lf 4362592311)) (node (lf 8781695141208057757862) (lf 882806691161735176) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539321)) (node (node (lf 14563860617) (lf 1026915279751774252) (lf 14563860617) (lf 14563860617)) (node (lf 56630687899719) (lf 1026932872340865100) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 7305649324896429572116) (lf 974899) (lf 974899)) (lf 126453166161972)) (node (node (lf 55528894308389) (lf 1026920777309929524) (lf 55528894308389) (lf 55528894308389)) (node (lf 129756131049612) (lf 1130534357481406472) (lf 129756131049612) (lf 129756131049612)) (node (lf 17249018049) (lf 101166210138144) (lf 17249018049) (lf 17249018049)) (lf 1117015861950873696)) (node (node (lf 106114751766673) (lf 8486403093894271664182) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 138001461477438) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 8781541983078813581350) (lf 3195205) (lf 3195205)) (lf 7379562406379015110684))) (node (node (node (lf 112711552868493) (lf 1026926274868150312) (lf 112711552868493) (lf 112711552868493)) (node (lf 141300197744825) (lf 123158187999296) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139051561) (lf 8191264170624869285896) (lf 57731139051561) (lf 57731139051561)) (lf 918820095219302428)) (node (node (lf 85772310036618) (lf 864785692495446060) (lf 85772310036618) (lf 85772310036618)) (node (lf 40136939708425) (lf 15301640278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 891795194289324054) (lf 1728691) (lf 1728691)) (lf 12214919222)) (node (node (lf 1324087979945549858) (lf 12885426228) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5839151171) (lf 1130514567211335702) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 999910174259494944) (lf 3227913) (lf 3227913)) (lf 1138794)) (node (node (lf 837769598262853778) (lf 100062672404534) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17181712600) (lf 6493884492663606050824) (lf 17181712600) (lf 17181712600)) (node (lf 3211601) (lf 1071957878195994672) (lf 3211601) (lf 3211601)) (lf 8265060165114212745244))))) (node (node (node (node (node (lf 548883) (lf 85767947468828) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 1026920777712959542) (lf 1499191) (lf 1499191)) (node (lf 6778806307) (lf 7305577260705321746440) (lf 6778806307) (lf 6778806307)) (node (lf 3490135) (lf 882809992917844030) (lf 3490135) (lf 3490135))) (node (node (lf 6346382602072256233604) (lf 109956934729768) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9445602264933595545776) (lf 126456722931776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 5682263784414951669772) (lf 136904835916005) (lf 136904835916005)) (lf 1116978478823964700)) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286981) (lf 1035951066443415642) (lf 5973286981) (lf 5973286981)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543)) (lf 1008908580441292858)) (node (node (lf 100066766635142) (lf 1035937872303685684) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728659) (lf 1130493676758532122) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301)) (lf 819740897712603164))) (node (node (node (lf 1597587) (lf 1026906484061798428) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925142) (lf 918836585679126586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076771388835266596) (lf 792708304429383688) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457381) (lf 1044953873154637912) (lf 3457381) (lf 3457381))) (node (node (lf 3422724115) (lf 125351037157416) (lf 3422724115) (lf 3422724115)) (node (lf 15235342531) (lf 109958277054536) (lf 15235342531) (lf 15235342531)) (node (lf 7315742821) (lf 792710503452639244) (lf 7315742821) (lf 7315742821)) (lf 125353654517800)) (node (node (lf 270359) (lf 94564040491052) (lf 270359) (lf 270359)) (node (lf 972888033719779464) (lf 1117015860944126048) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 141303956299961) (lf 8191210135125922136086) (lf 141303956299961) (lf 141303956299961)) (lf 109960491778120)) (node (node (lf 58827831877675) (lf 123151745499188) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348809) (lf 138002265882656) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457321) (lf 999900283352629284) (lf 3457321) (lf 3457321)) (lf 774704903586414620))) (node (node (node (lf 13221568645) (lf 102258474123304) (lf 13221568645) (lf 13221568645)) (node (lf 1126003273486450842) (lf 126456320278586) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 61029808365639) (lf 8781397851398063046664) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391859) (lf 8781560015069509140550) (lf 3391859) (lf 3391859))) (node (node (lf 10537312403) (lf 126450951569448) (lf 10537312403) (lf 10537312403)) (node (lf 13758963909) (lf 112157300277324) (lf 13758963909) (lf 13758963909)) (node (lf 1958094) (lf 5682272796012252938260) (lf 1958094) (lf 1958094)) (lf 1116987274916986924)) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 5167996997) (lf 137997836353544) (lf 5167996997) (lf 5167996997)) (node (lf 1007725) (lf 7305658335394219212826) (lf 1007725) (lf 1007725)) (lf 123154631229530)) (node (node (lf 846773498580074636) (lf 837769592289312822) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16711885001) (lf 138001460477994) (lf 16711885001) (lf 16711885001)) (node (lf 3408183) (lf 972878685722574886) (lf 3408183) (lf 3408183)) (lf 7527091322972686172188))) (node (node (node (lf 900799099506311300) (lf 100062672109608) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12886466742) (lf 112163071557696) (lf 12886466742) (lf 12886466742)) (node (lf 7047274597) (lf 1044936277747367944) (lf 7047274597) (lf 7047274597)) (lf 3416479)) (node (node (lf 14564139145) (lf 7527091331768779194412) (lf 14564139145) (lf 14564139145)) (node (lf 113812943986883) (lf 1117004865827848268) (lf 113812943986883) (lf 113812943986883)) (node (lf 679987) (lf 1044936278552674324) (lf 679987) (lf 679987)) (lf 837769595577647158)) (node (node (lf 88253503491431971867082756) (lf 1035930175722176564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714443) (lf 972854493581082636) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 122058139484192) (lf 3195139) (lf 3195139)) (lf 125353654567012)) (node (node (lf 12886352016) (lf 8265060179407863906358) (lf 12886352016) (lf 12886352016)) (node (lf 1827022) (lf 138003206307928) (lf 1827022) (lf 1827022)) (node (lf 3211591) (lf 101166881308714) (lf 3211591) (lf 3211591)) (lf 8412580074508629049372)))) (node (node (node (node (lf 1138821) (lf 1008892084881145884) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503578646) (lf 12214681654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 6493929528659879837704) (lf 15504023779) (lf 15504023779)) (node (lf 3293529) (lf 891820490707484740) (lf 3293529) (lf 3293529))) (node (node (lf 7527046286980775231620) (lf 1117002666804314152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1153027620096901296) (lf 918844280918343752) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1117020816129425608) (lf 7010429357724455305228) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060122664)) (node (node (lf 18143888187405) (lf 8265042159511796252716) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286921) (lf 125351439925338) (lf 5973286921) (lf 5973286921)) (node (lf 7986798679) (lf 8191102048734865047574) (lf 7986798679) (lf 7986798679)) (lf 12483387450)) (node (node (lf 26940786663461) (lf 112156226453556) (lf 26940786663461) (lf 26940786663461)) (node (lf 14497235140) (lf 1130500273828397082) (lf 14497235140) (lf 14497235140)) (node (lf 3227925) (lf 8560036937906308562980) (lf 3227925) (lf 3227925)) (lf 85767678656540))) (node (node (node (lf 1409359877) (lf 10469851164) (lf 1409359877) (lf 1409359877)) (node (lf 136902151184567) (lf 1008908577555529786) (lf 136902151184567) (lf 136902151184567)) (node (lf 125909316706469) (lf 6493992579054663139336) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 7969885257028256448574) (lf 3457383) (lf 3457383))) (node (node (lf 10403094675) (lf 125351037190184) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 9150593976835685220424) (lf 1613893) (lf 1613893)) (node (lf 893005) (lf 1071933684510359564) (lf 893005) (lf 893005)) (lf 136348770959400)) (node (node (lf 516123) (lf 1116987273641639980) (lf 516123) (lf 516123)) (node (lf 1044953874296242312) (lf 9150621013826612281444) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 141303956054201) (lf 8781541974282720559126) (lf 141303956054201) (lf 141303956054201)) (lf 112159514902604)) (node (node (lf 1342130966965346338) (lf 1026943867054456884) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1549291054346977352) (lf 792723702222815268) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244331) (lf 101166210170918) (lf 3244331) (lf 3244331)) (lf 774704904928591900))) (node (node (node (lf 11074183301) (lf 5771788328) (lf 11074183301) (lf 11074183301)) (node (lf 12685107357) (lf 900825484362317888) (lf 12685107357) (lf 12685107357)) (node (lf 128108608643239) (lf 891787497708011528) (lf 128108608643239) (lf 128108608643239)) (node (lf 3252619) (lf 8560289158177139441734) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 819749693805723692) (lf 10537312389) (lf 10537312389)) (node (lf 125907571875973) (lf 112157300310092) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944113) (lf 6125012668180596998164) (lf 7449944113) (lf 7449944113)) (lf 102263909990452)) (node (node (lf 1017911383462019235) (lf 837769590141796404) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6241755205) (lf 138001058430984) (lf 6241755205) (lf 6241755205)) (node (lf 2056429) (lf 999900282681540634) (lf 2056429) (lf 2056429)) (lf 1106010)) (node (node (lf 1062952877763625100) (lf 102266795671606) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 104576584816600607743361050) (lf 138001058758704) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375425) (lf 7305766428382346068006) (lf 3375425) (lf 3375425)) (lf 819740901202378780))) (node (node (node (lf 1155085) (lf 102261695397928) (lf 1155085) (lf 1155085)) (node (lf 175926223028272) (lf 1008911876090445888) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274569) (lf 7969876220142187741192) (lf 7047274569) (lf 7047274569)) (lf 3539325)) (node (node (lf 972878684649324680) (lf 819749697295401004) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8486430125394151096454) (lf 7114276950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 8560262109091584475156) (lf 2023635) (lf 2023635)) (lf 100064886997046)) (node (node (lf 94569074278532) (lf 918839882200645684) (lf 94569074278532) (lf 94569074278532)) (node (lf 6510190665) (lf 137998775877654) (lf 6510190665) (lf 6510190665)) (node (lf 3326211) (lf 972885277557686304) (lf 3326211) (lf 3326211)) (lf 15301959780)) (node (node (lf 3557187603) (lf 112162400469046) (lf 3557187603) (lf 3557187603)) (node (lf 6510338081) (lf 1130512370872401982) (lf 6510338081) (lf 6510338081)) (node (lf 3342663) (lf 1071965570347876394) (lf 3342663) (lf 3342663)) (lf 900805693421453340)))) (node (node (node (node (lf 1138823) (lf 1116978477548650524) (lf 1138823) (lf 1138823)) (node (lf 135802505339063) (lf 900822186095870010) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007331) (lf 8191029983444245594120) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 1044942878038360132) (lf 3440987) (lf 3440987))) (node (node (lf 1695883) (lf 1008918473160097832) (lf 1695883) (lf 1695883)) (node (lf 5570601027) (lf 8486421118188385828936) (lf 5570601027) (lf 5570601027)) (node (lf 136355080077512) (lf 6493929530858903093260) (lf 136355080077512) (lf 136355080077512)) (lf 109960223064104)) (node (node (lf 10478164982626875817996) (lf 109962706092076) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 110514274869385) (lf 15435874394) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130743) (lf 7969786155846221561878) (lf 16712130743) (lf 16712130743)) (lf 1116998270033264704)) (node (node (lf 57727649128487) (lf 112157300195380) (lf 57727649128487) (lf 57727649128487)) (node (lf 14497120404) (lf 1130514567479771162) (lf 14497120404) (lf 14497120404)) (node (lf 3211553) (lf 7231916400593078714404) (lf 3211553) (lf 3211553)) (lf 1035913683047612444))) (node (node (node (lf 2483134469) (lf 837764092583575592) (lf 2483134469) (lf 2483134469)) (node (lf 1531963) (lf 12482986042) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040484) (lf 8560027915313891016712) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457387) (lf 8191327250706466537534) (lf 3457387) (lf 3457387))) (node (node (lf 12013723795) (lf 1026943867054456872) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 125357748158536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315497005) (lf 828753600296828940) (lf 7315497005) (lf 7315497005)) (lf 819749699509993516)) (node (node (lf 778303) (lf 1116987273641672748) (lf 778303) (lf 778303)) (node (lf 1486246157188956235) (lf 136354743648356) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1153058410315055288) (lf 747682203089240090) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1117004867103031372)) (node (node (lf 24741897609229) (lf 125351439925300) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 101166210785318) (lf 16711950553) (lf 16711950553)) (node (lf 3457325) (lf 828759099599880230) (lf 3457325) (lf 3457325)) (lf 900805692213329948))) (node (node (node (lf 1237127) (lf 136347495333928) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 900825485704495168) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 7231916385199915925512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 8560289168072744091736) (lf 3449251) (lf 3449251))) (node (node (lf 10134659209) (lf 94563771777068) (lf 10134659209) (lf 10134659209)) (node (lf 15369543813) (lf 1008918473831350348) (lf 15369543813) (lf 15369543813)) (node (lf 1657385143260479536) (lf 855765297221861396) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 9328869428)) (node (node (lf 24741763391493) (lf 100061329932340) (lf 24741763391493) (lf 24741763391493)) (node (lf 112713566560397) (lf 1130514566271811592) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941693) (lf 882795691481792544) (lf 1941693) (lf 1941693)) (lf 1035951068926492768)) (node (node (lf 3288703017) (lf 7527172402059630149686) (lf 3288703017) (lf 3288703017)) (node (lf 6510321741) (lf 999895882152001584) (lf 6510321741) (lf 6510321741)) (node (lf 3522881) (lf 7453376409769309945894) (lf 3522881) (lf 3522881)) (lf 837755298638151708))) (node (node (node (lf 1207006484530044932) (lf 105558888153128) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 106115691421881) (lf 12885639232) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047258153) (lf 8191246156226359771144) (lf 7047258153) (lf 7047258153)) (lf 85771235524636)) (node (node (lf 50031738724379) (lf 837764095804915756) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 15033172054) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 7010456384819777716246) (lf 2056371) (lf 2056371)) (lf 1035927979182309430)) (node (node (lf 125355869642884) (lf 1026926274868150324) (lf 125355869642884) (lf 125355869642884)) (node (lf 184724396539976) (lf 1130500273559961622) (lf 184724396539976) (lf 184724396539976)) (node (lf 3383707) (lf 999907975236206624) (lf 3383707) (lf 3383707)) (lf 15436177510)) (node (node (lf 12282388627) (lf 12214517814) (lf 12282388627) (lf 12282388627)) (node (lf 140752589668568) (lf 5460866824533992112136) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293515) (lf 972878686393663536) (lf 3293515) (lf 3293515)) (lf 109961632350236)))) (node (node (node (node (lf 1204363) (lf 1008892085552283676) (lf 1204363) (lf 1204363)) (node (lf 105015642742935) (lf 918836584336949306) (lf 105015642742935) (lf 105015642742935)) (node (lf 55531981545509) (lf 7010456377123196321800) (lf 55531981545509) (lf 55531981545509)) (node (lf 3514795) (lf 1071965575314260038) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 1117004865827602472) (lf 11879456909) (lf 11879456909)) (node (lf 14161584323) (lf 1026930672914841672) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261609034) (lf 693631311247785996) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9328836648)) (node (node (lf 103364630364300) (lf 8412634126500250615852) (lf 103364630364300) (lf 103364630364300)) (node (lf 119310502109321) (lf 1026943867457142880) (lf 119310502109321) (lf 119310502109321)) (node (lf 13872496543863466164312) (lf 999900282413105174) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1008916276754251848)) (node (node (lf 57727112224777) (lf 123151745466420) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232641372183) (lf 138000520839200) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 8191147092427720228900) (lf 3162407) (lf 3162407)) (lf 774704901304713244))) (node (node (node (lf 4630814725) (lf 94565113888808) (lf 4630814725) (lf 4630814725)) (node (lf 11585104749883086422042) (lf 1026922976736215098) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 7010510420318724866056) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 8191327254005001420868) (lf 3457393) (lf 3457393))) (node (node (lf 1220629) (lf 1035953265466703912) (lf 1220629) (lf 1220629)) (node (lf 125907571876035) (lf 136352864600136) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 909828289194442764) (lf 1957999) (lf 1957999)) (lf 94567328858156)) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 113263389532298) (lf 137999045009434) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007723) (lf 738675004102967322) (lf 1007723) (lf 1007723)) (lf 126452897726550)) (node (node (lf 11068532859376786292748) (lf 136347495776308) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 2040025) (lf 1130525563401519142) (lf 2040025) (lf 2040025)) (node (lf 3424565) (lf 855785095410728998) (lf 3424565) (lf 3424565)) (lf 1008892084880834588))) (node (node (node (lf 145138219294724) (lf 100061329932328) (lf 145138219294724) (lf 145138219294724)) (node (lf 106115691405495) (lf 8265060184905422045248) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076843046387410583718) (lf 891813890416492552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075)) (node (node (lf 14564139159) (lf 94565113954348) (lf 14564139159) (lf 14564139159)) (node (lf 56630687883331) (lf 9150611993433217990732) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715)) (lf 136348502523956)) (node (node (lf 55528088969221) (lf 12214255668) (lf 55528088969221) (lf 55528088969221)) (node (lf 1062962225558880396) (lf 1130484879725854732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248821441) (lf 96760244813856) (lf 17248821441) (lf 17248821441)) (lf 1117015862219309152)) (node (node (lf 105564995944592) (lf 900819988146356278) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690034775) (lf 138001998348358) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227973) (lf 8781559997477323096102) (lf 3227973) (lf 3227973)) (lf 7527136358968959959068))) (node (node (node (lf 95118293049477) (lf 105560230330408) (lf 95118293049477) (lf 95118293049477)) (node (lf 141300197744817) (lf 1026926275271098432) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032777) (lf 8191327221019652587528) (lf 8121032777) (lf 8121032777)) (lf 1008892087766876188)) (node (node (lf 102265051635850) (lf 8265006130714777223212) (lf 102265051635850) (lf 102265051635850)) (node (lf 5973286983) (lf 15435874390) (lf 5973286983) (lf 5973286983)) (node (lf 1126035161941164210) (lf 6125057705276382412822) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 12214951990)) (node (node (lf 1324114368224616482) (lf 918844280247222324) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5839151123) (lf 1130525562327777302) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 1044953867785797664) (lf 3260681) (lf 3260681)) (lf 16644104312)) (node (node (lf 1387172460461703204) (lf 12214550582) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1859683) (lf 7305541231908302716936) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7305766433879904206896) (lf 3244369) (lf 3244369)) (lf 8412634117704157593628))))) (node (node (node (node (node (lf 548899) (lf 1026906483659030556) (lf 548899) (lf 548899)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 8191020976244990836744) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 891817192172601406) (lf 3178841) (lf 3178841))) (node (node (lf 7526974222789667537028) (lf 1008916274136809512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1153027620231151800) (lf 1116998268758081600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608659657) (lf 666609712812425228) (lf 128108608659657) (lf 128108608659657)) (lf 10470088732)) (node (node (lf 18143888236557) (lf 7527172396562072010796) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028805) (lf 123152416637018) (lf 7047028805) (lf 7047028805)) (node (lf 8121147495) (lf 7010510428015306260502) (lf 8121147495) (lf 8121147495)) (lf 1026922978950807610)) (node (node (lf 126455045701766) (lf 1117002666804314164) (lf 126455045701766) (lf 126455045701766)) (node (lf 14564352197) (lf 1130494776270176282) (lf 14564352197) (lf 14564352197)) (node (lf 3260685) (lf 7010510435711887654948) (lf 3260685) (lf 3260685)) (lf 837755296490520604))) (node (node (node (lf 1597603) (lf 9150611967044938924060) (lf 1597603) (lf 1597603)) (node (lf 9076626847213796245654) (lf 9150503897146556252218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678076773038304034852) (lf 972852292208558088) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3539301) (lf 1071975470918910040) (lf 3539301) (lf 3539301))) (node (node (lf 5570207763) (lf 7114244136) (lf 5570207763) (lf 5570207763)) (node (lf 14161633475) (lf 13422510152) (lf 14161633475) (lf 14161633475)) (node (lf 7315742797) (lf 855760899175350284) (lf 7315742797) (lf 7315742797)) (lf 126453166161960)) (node (node (lf 516129) (lf 1008900880974135340) (lf 516129) (lf 516129)) (node (lf 1044945627757707400) (lf 15033253984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905775456473) (lf 8781532967083465801750) (lf 136905775456473) (lf 136905775456473)) (lf 1117002667811340360)) (node (node (lf 1342104577746755618) (lf 125351037190196) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 66526963769431) (lf 138003608223776) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522857) (lf 1044936279626416164) (lf 3522857) (lf 3522857)) (lf 774704903854850076))) (node (node (node (lf 10000375941) (lf 105557411659816) (lf 10000375941) (lf 10000375941)) (node (lf 1126004372998078618) (lf 12483117114) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808136231) (lf 792708304429465608) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 8191327255104513048646) (lf 3424627) (lf 3424627))) (node (node (lf 10537312389) (lf 1117019159478976552) (lf 10537312389) (lf 10537312389)) (node (lf 125907840344261) (lf 13690912844) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040902862) (lf 675621310113693716) (lf 16040902862) (lf 16040902862)) (lf 11543863340)) (node (node (lf 15235063971) (lf 1116987273641803820) (lf 15235063971) (lf 15235063971)) (node (lf 6241755211) (lf 1130493675550572552) (lf 6241755211) (lf 6241755211)) (node (lf 893021) (lf 8560036932408750424090) (lf 893021) (lf 893021)) (lf 9329000538)) (node (node (lf 1062952877965025444) (lf 8264979114614571089974) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 52232909840411) (lf 138001997414442) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 999900283486847014) (lf 3359035) (lf 3359035)) (lf 819740900128636956))) (node (node (node (lf 1155211) (lf 1116992771199516712) (lf 1155211) (lf 1155211)) (node (lf 12819316918) (lf 1008911876090413120) (lf 12819316918) (lf 12819316918)) (node (lf 66527500755045) (lf 1071957875511640072) (lf 66527500755045) (lf 66527500755045)) (lf 3441021)) (node (node (lf 101165137297544) (lf 819749695953223724) (lf 101165137297544) (lf 101165137297544)) (node (lf 127007083520195) (lf 13691076684) (lf 127007083520195) (lf 127007083520195)) (node (lf 111830139851395718072385586) (lf 7305793440084505690132) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 864791193073483830)) (node (node (lf 88255274378863047984037892) (lf 1116994970222805044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972615) (lf 1130488178797658132) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 127555697704992) (lf 3227907) (lf 3227907)) (lf 1117018060974129252)) (node (node (lf 1466419) (lf 8412634131997808754742) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 122058139721822) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 855780690384781354) (lf 3227975) (lf 3227975)) (lf 864776897476165660)))) (node (node (node (node (lf 1204357) (lf 1026906483659063324) (lf 1204357) (lf 1204357)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789635) (lf 7010438362724686807048) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 909834889216999492) (lf 3342681) (lf 3342681))) (node (node (lf 1187979) (lf 13422362664) (lf 1187979) (lf 1187979)) (node (lf 1597507) (lf 918844281186779208) (lf 1597507) (lf 1597507)) (node (lf 136355080093924) (lf 7453151215494289850380) (lf 136355080093924) (lf 136355080093924)) (lf 9328558120)) (node (node (lf 51129505521685) (lf 8412616112101741101100) (lf 51129505521685) (lf 51129505521685)) (node (lf 7047028745) (lf 1117018059967332442) (lf 7047028745) (lf 7047028745)) (node (lf 7986798647) (lf 7231916392896497319958) (lf 7986798647) (lf 7986798647)) (lf 900825487650652224)) (node (node (lf 22542605918217) (lf 1008918473160097844) (lf 22542605918217) (lf 22542605918217)) (node (lf 14497235092) (lf 138001058578458) (lf 14497235092) (lf 14497235092)) (node (lf 3277077) (lf 855774093314965540) (lf 3277077) (lf 3277077)) (lf 85767947091996))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (node (lf 16711622839) (lf 12482953274) (lf 16711622839) (lf 16711622839)) (node (lf 128108474179749) (lf 828752500516749320) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359083) (lf 8191246185913173721150) (lf 3359083) (lf 3359083))) (node (node (lf 12013707411) (lf 7114276904) (lf 12013707411) (lf 12013707411)) (node (lf 55530505150531) (lf 123158724870216) (lf 55530505150531) (lf 55530505150531)) (node (lf 892973) (lf 6493992581253686394892) (lf 892973) (lf 892973)) (lf 1105960)) (node (node (lf 778267) (lf 11543429164) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 136904835801273) (lf 8191327228716233981974) (lf 136904835801273) (lf 136904835801273)) (lf 1008918476045942860)) (node (node (lf 1417261) (lf 123152416636980) (lf 1417261) (lf 1417261)) (node (lf 1549304248486510664) (lf 792723702625468452) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3309867) (lf 891803990382428198) (lf 3309867) (lf 3309867)) (lf 819740897712701468))) (node (node (node (lf 13221666949) (lf 6040223784) (lf 13221666949) (lf 13221666949)) (node (lf 12953559213) (lf 8265042170506912530496) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777095) (lf 999873890375516168) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375481) (lf 8781650087062056714310) (lf 3375481) (lf 3375481))) (node (node (lf 5838921751) (lf 837764092583641132) (lf 5838921751) (lf 5838921751)) (node (lf 15369609413) (lf 1117004865827717196) (lf 15369609413) (lf 15369609413)) (node (lf 909361) (lf 693635709294297108) (lf 909361) (lf 909361)) (lf 105562444922932)) (node (node (lf 1351717) (lf 864791188308672564) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 1130507969201946632) (lf 5167947789) (lf 5167947789)) (node (lf 2056381) (lf 8191210137324945391642) (lf 2056381) (lf 2056381)) (lf 1138778)) (node (node (lf 8707709976289488437388) (lf 7527136373262611120182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510321755) (lf 1130507971886301232) (lf 6510321755) (lf 6510321755)) (node (lf 3408193) (lf 7969849215037097885734) (lf 3408193) (lf 3408193)) (lf 100066027552796))) (node (node (node (lf 42334217805837) (lf 1116994970222805032) (lf 42334217805837) (lf 42334217805837)) (node (lf 175926223028256) (lf 1026926274868363328) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047274537) (lf 8560172030501967134728) (lf 7047274537) (lf 7047274537)) (lf 3383707)) (node (node (lf 118759605059720) (lf 9150404810258172526636) (lf 118759605059720) (lf 118759605059720)) (node (lf 1035937878814244998) (lf 737366) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023603) (lf 693636808134836246) (lf 2023603) (lf 2023603)) (lf 1008906381149601846)) (node (node (lf 125355869642914) (lf 105558888153140) (lf 125355869642914) (lf 125355869642914)) (node (lf 630857) (lf 1130493676490096662) (lf 630857) (lf 630857)) (node (lf 3416479) (lf 999906875724562464) (lf 3416479) (lf 3416479)) (lf 126453166194790)) (node (node (lf 3959873587) (lf 100061598629942) (lf 3959873587) (lf 3959873587)) (node (lf 6510321697) (lf 1130514569895690302) (lf 6510321697) (lf 6510321697)) (node (lf 3162443) (lf 882806693846089776) (lf 3162443) (lf 3162443)) (lf 8265042150715703230492)))) (node (node (node (node (lf 1204359) (lf 10469720092) (lf 1204359) (lf 1204359)) (node (lf 101717107859607) (lf 8265042167208377647162) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 6051225685288554807304) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 972886383511928902) (lf 3490139) (lf 3490139))) (node (node (lf 1695879) (lf 1026932871938015272) (lf 1695879) (lf 1695879)) (node (lf 5033746499) (lf 918844282260521032) (lf 5033746499) (lf 5033746499)) (node (lf 59930565173323) (lf 8781325796003048243212) (lf 59930565173323) (lf 59930565173323)) (lf 109960491499560)) (node (node (lf 86322065875085) (lf 918828887755554860) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125705) (lf 136347495776346) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781943) (lf 8560081966206000955414) (lf 16577781943) (lf 16577781943)) (lf 12886007872)) (node (node (lf 57727112241161) (lf 1117004865827602484) (lf 57727112241161) (lf 57727112241161)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277089) (lf 7305703376888051138596) (lf 3277089) (lf 3277089)) (lf 85769020833820))) (node (node (node (lf 4630618117) (lf 864785690750451752) (lf 4630618117) (lf 4630618117)) (node (lf 34638576050203) (lf 8412724206189379584058) (lf 34638576050203) (lf 34638576050203)) (node (lf 1044961022799544484) (lf 747672307753074696) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3285391) (lf 8781695118660283990078) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 123152416636968) (lf 14161207443) (lf 14161207443)) (node (lf 11953940559313576148996) (lf 126457259802696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676941) (lf 7305658327697637818380) (lf 15906676941) (lf 15906676941)) (lf 837764098019508268)) (node (node (lf 53330676293661) (lf 11543461932) (lf 53330676293661) (lf 53330676293661)) (node (lf 1486246157188948034) (lf 15435907174) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1121531562716496056) (lf 84665214173210) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 123154362794070)) (node (node (lf 26941055082509) (lf 1117018059967332404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843417) (lf 101166210834470) (lf 1843417) (lf 1843417)) (node (lf 3522861) (lf 7010555472807673069606) (lf 3522861) (lf 3522861)) (lf 918820090991247388))) (node (node (node (lf 1368199) (lf 426024) (lf 1368199) (lf 1368199)) (node (lf 35738356244535) (lf 109964048269376) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394310) (lf 7305703361494888349704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473785) (lf 8781695136252470034526) (lf 3473785) (lf 3473785))) (node (node (lf 12416376981) (lf 94564040212524) (lf 12416376981) (lf 12416376981)) (node (lf 8412634141899923931268) (lf 9150593979034708475980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007735) (lf 909808493555613716) (lf 1007735) (lf 1007735)) (lf 125353386082356)) (node (node (lf 55528357437477) (lf 100061598367796) (lf 55528357437477) (lf 55528357437477)) (node (lf 129756131049668) (lf 1130525561388253192) (lf 129756131049668) (lf 129756131049668)) (node (lf 140754267504828) (lf 909817289648668704) (lf 140754267504828) (lf 140754267504828)) (lf 123154362876000)) (node (node (lf 4362477613) (lf 900819986804178998) (lf 4362477613) (lf 4362477613)) (node (lf 6510321693) (lf 1130525564072607792) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 7969885243834116915238) (lf 3547567) (lf 3547567)) (lf 8264979100320919928860))) (node (node (node (lf 95118293082253) (lf 105559156588584) (lf 95118293082253) (lf 95118293082253)) (node (lf 106115691421873) (lf 8412724209487914467392) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738633) (lf 8560181037701221892104) (lf 66527500738633) (lf 66527500738633)) (lf 819740903416971292)) (node (node (lf 6107389979) (lf 102266124582956) (lf 6107389979) (lf 6107389979)) (node (lf 4899528773) (lf 1035953265466703958) (lf 4899528773) (lf 4899528773)) (node (lf 1859795) (lf 8191048005539336503318) (lf 1859795) (lf 1859795)) (lf 100064887128118)) (node (node (lf 1368103) (lf 1035933474257109044) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 1071965570347876384) (lf 3178761) (lf 3178761)) (lf 136348770959466)) (node (node (lf 12550824099) (lf 1008906378532306998) (lf 12550824099) (lf 12550824099)) (node (lf 15101313240) (lf 6051162634893771505672) (lf 15101313240) (lf 15101313240)) (node (lf 3457357) (lf 999900284157935664) (lf 3457357) (lf 3457357)) (lf 918820091662532636)))) (node (node (node (node (lf 1335435) (lf 9150593952646429409308) (lf 1335435) (lf 1335435)) (node (lf 135802505322663) (lf 918836584605384762) (lf 135802505322663) (lf 135802505322663)) (node (lf 107598678076773038304280644) (lf 7305604282303086018568) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375461) (lf 972888582535184458) (lf 3375461) (lf 3375461))) (node (node (lf 11879456905) (lf 13690830888) (lf 11879456905) (lf 11879456905)) (node (lf 15235326147) (lf 109958277021768) (lf 15235326147) (lf 15235326147)) (node (lf 109412288167125515646877738) (lf 6493947545257412608012) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 9328869416)) (node (node (lf 846763051944411276) (lf 918828889097732140) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595131529) (lf 9150612004428334268512) (lf 128106595131529) (lf 128106595131529)) (node (lf 1693419988264583272) (lf 1044936278686892054) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1026930675263766600)) (node (node (lf 57727649128457) (lf 125351037157428) (lf 57727649128457) (lf 57727649128457)) (node (lf 103367511432038939215151174) (lf 16845832224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 8560081973902582349860) (lf 3211559) (lf 3211559)) (lf 6715389547731715719196))) (node (node (node (lf 9463472261) (lf 1116987273641295912) (lf 9463472261) (lf 9463472261)) (node (lf 1126004373065261234) (lf 9150611983537613340730) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 61029942616135) (lf 7305658325498614562824) (lf 61029942616135) (lf 61029942616135)) (node (lf 3482023) (lf 8560262135479863541828) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465171) (lf 125351439925288) (lf 29139004465171) (lf 29139004465171)) (node (lf 13758931139) (lf 112156226535500) (lf 13758931139) (lf 13758931139)) (node (lf 7449960551) (lf 972878683977744396) (lf 7449960551) (lf 7449960551)) (lf 1008900883859898412)) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 137999850315814) (lf 112163810721930) (lf 112163810721930)) (node (lf 1007707) (lf 6493992588950267789338) (lf 1007707) (lf 1007707)) (lf 9329000534)) (node (node (lf 11068532859376786243596) (lf 868404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 136904298930377) (lf 1071947978631921702) (lf 136904298930377) (lf 136904298930377)) (node (lf 3473717) (lf 882806693175001126) (lf 3473717) (lf 3473717)) (lf 1026906483658752028))) (node (node (node (lf 145140366778372) (lf 1008906378532012072) (lf 145140366778372) (lf 145140366778372)) (node (lf 105565935583414) (lf 8412634137495366893632) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870068535266164902) (lf 909828288926007304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847)) (node (node (lf 12416360585) (lf 1116987273641361452) (lf 12416360585) (lf 12416360585)) (node (lf 1468220762355195970) (lf 125358016593996) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1007667) (lf 7305658332095684329492) (lf 1007667) (lf 1007667)) (lf 136348770959412)) (node (node (lf 29140078338053) (lf 864793387331960884) (lf 29140078338053) (lf 29140078338053)) (node (lf 129756131000460) (lf 1130488178260787212) (lf 129756131000460) (lf 129756131000460)) (node (lf 141303889002688) (lf 882802288551657504) (lf 141303889002688) (lf 141303889002688)) (lf 15033491552)) (node (node (lf 12886352044) (lf 109963377180726) (lf 12886352044) (lf 12886352044)) (node (lf 15034212558) (lf 138002266783818) (lf 15034212558) (lf 15034212558)) (node (lf 3293509) (lf 8191327237512327004198) (lf 3293509) (lf 3293509)) (lf 864776896133988380))) (node (node (node (lf 112710479093893) (lf 1116998268757737512) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115557171377) (lf 9150611986836148224064) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032745) (lf 8560262102494514708488) (lf 8121032745) (lf 8121032745)) (lf 1026906486276390940)) (node (node (lf 837755303000948874) (lf 8412580083304722071596) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 7047028807) (lf 868438) (lf 7047028807) (lf 7047028807)) (node (lf 991349) (lf 738672805079711766) (lf 991349) (lf 991349)) (lf 918836587893719098)) (node (node (lf 10847144912192706764834) (lf 109956934729780) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6107586579) (lf 1130531059885998102) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 1044957166320730144) (lf 3326217) (lf 3326217)) (lf 16644137080)) (node (node (lf 1387172460461703188) (lf 8412724203990356328502) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 7305793455477668479024) (lf 3342673) (lf 3342673)) (lf 8486421093999130017820))))))
set_option maxRecDepth 524288 in
private def p25653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153c2a685c10b7a175c32a865b0ba209cc0e8819f03a6148c4a483a303963c94074426b8a76232407e8b3f00b62d9c2a18a4704562a244df822f167617345d484f509d23c74114817703d6140c278854d04d62dfc0fe85bf0c7e16940d08463090611e455d8b33171f0b242194b7f919203f459f805b16ce08ac4df854f0a9a053c0a9894916e3071c0e6809d03c917360f5814b047606642e64b6797522d9c07345c98cca1722104c09d04112dbe2ff85cb0b112cfe5c780fd1706049c788821317212cf6033809d03823c2a508c6530ba103f659e80fd163213cc1c783b7164e0f8457f83dd172d15be1f383e081fb23242b78b3d01fa2832104c1c103c103f65d4820900d2152c2a78f291422095414487790a8603f476981210046003c04e818516e205e459b8f3116de26fc0c7815b03222d045998b7f090e0192104c54b0a9e3ca4508825505120a1c3bc820704123b4c01181850a9e01a42a180fd02422c64278853b0a9a2cfc11889bf1e622cec5d5815302b625245998083086a2b9c23183d1095a3ce628f8f378a92194433286629e2f0b3c21c4ee18b7e3a1e31f85a4970b0dbc55d4b6b801e00fc09080fe967b150c59e8069015a032407f4b3d8ade09547948a111e722d0c79b8b6b017a1de45c78231141a2cf4743856f119207bc1048207137e2cec5c381ff1dc217045c285d7033a3c5a79cc54f0a96037c1434f378a9e152c06b82869e6b0edc1c7456f8ade3a1a799c54304f209822b7c56f14193cc60348543020203f42a78023001e02b40b681c10241184e33286128b8f121421a456f83de232429d85c7167613fc285856f137d171e0f789bf0a06232429d85430476171c33785b91e62099c5ed4f3189e2153427989bf03fa07fc0a7815b017a2ccc21a852f071d3cbe0ec826c8ca719543294b7997222ea45bc4f2d97522e3a795c50303d607fa794c2691e523a1a508c54314223ca650682571511173613685cd0b8d3c9e0f581fc88cf119c7394f2580d2150c056811701fd3c8e5c5849b17293b7678e81d10a9e152c2a18edc9e430dac2624f1f8a86084c1334b69813616725b3c0ad1da52d860a1816c96bb2d845b38b5d020a2d7a5b3c10d020e2d9a5b0cb69170604245b0414b8a06052a78ec54304ce08ac1314ba5974a04945bd414b83d6052a788cf1116d6048c5b64f1b9736048c0928b8b17522dca78cc0e509e6037c1c745a98cba16a278bc65b0a3d2d1e0c68193168d15ee326857a96a72d547548b52829707f40a5823a9e2b19bc2e34f138a0607f4765851e9e2304940958b828b07197c2c14eed970e2e542238ea9172539d627385491cea190a30fc42109ce3bb430f4f0b809202122d5c59f0cbe16aa2cec067007e02122b5c0d50235158e2ce85a10ac615ac2bb85eb1e1601822f3c64d0bcd3bc60a0817c975301a45d44bcd9e122f342a18ef09e1f3c345cb813316d53c36095812f16f93c2e00182e082bb01240b6415982b623820aac15502ba056446d4f09899e05d2783c05704220612782c54304f208441304f0383a2071a779cef30b393c0624381729dff19742ce4efd84560a3277dc36307c9178e32e85e29df3150c03480fc9def13d4274805500ae089c7724ef584f2098a779c65d0aed3bc610882669ddf150c1314eed8cde190a748c06b1d213b9e2b585a08c6319943184ba98a863b9a0baceed175105be0b7801102e93bb62a18123024a2e645c08eeb80d23b9a774c14102f53b9e05981009dcb150c1334ee380ae3b860a181849dbf08bc299463d89aa15ce2b9863c9dbb0a341314edb80b20a641774ed98026009c0b646618cc2152276bc4f31dab0b241c64ed38a863b4603481009d730d9c1f245c5875224ba2bac22f0a6915be11d85c70b9215d42b785b90c9e17140fe851f0322082a0a5ceb90b8d05260a4814b09f93b3e1dc8ecd891214c275aceb50b8d3b2e32885bb8cca16ea764c2c5071915c632985711d8f17441364ec583a209b2761c5150ab608b429a4ec1828e00a22e6c5750b993afe137820d0b9a170e33785c29d7b04dc1374ebb8192046a75cc66f0b713ade0ff8e958a923a542de452189fe1482323c64709cd184633786109d6b19bc32746038cde180a121c54304853ace32a85bc9d6312dc16783569d5f0ed42ac85309d5b0acc00485d90cba1582755c1451d450ce615083389d5301ac1b082a106813a9e74e82ff18e53a962ac8538848b150c12582449d47150c1224ea181260f7a74fc24f0aad3a7618582fd18ed0bae02c82ea9d37025404b80289d3314042138e978a92188c74ac6550ccd051e0a2814709f93a4e02c836105d53a461b183409d1f0164298851305e53a361b580989d17156c29c4e898a2614da743c543148d3a16029809f00c93a0e029831f00c90ce6035836106713a062a4826d0cc619942e74e7f84a6155a73ec2510aad39ee1e8853f0662129c73cc3c91cef15243088e758cde1982739c4ff0a3e1084738c6510c4319943104e6f89e639b625d85569cd714fc1e88331079939a62ac822f1ccf0f0c29a4e65817603ea731c4ff0a161482730c383070a00a272fc54103de095c11c4e5d879e14fc1ee83790791299e53383a70752293a533ca4d0756299a4ebce5d13ae0eac4f84e5d874e0ea44ec4e5b82f2068228ec4ff0a3939661b7837315ad) (q (ReplayFast.packedGroup 6 0x222b2c565001115862b0800896b3140c7934b578a7e2d9a5aac5131d9d2d4e0288e82811b019c046408980ce02220c2c05703090cee035833a867f01ac19f418980ae06220c3c057030d062e02b818a8483150c12042ed80b20bb2069c05501a5021e0338086810b019c042408b80ce022a032c05300c9091e2a18246847f150c11f4b4d80d2399207dc06901f503fe03480fe85df016417742f180b20bc20bac32f02e900960128b5296970a847494b4580863a125a1c02516b52d060128b56948700945aa4811804a2d2a3ffc025168916d60128b408b3b00945a1458b804a2d622b5c5790cbe162c06044f58b7e0d0631f85b485e712ec0e342b98572041c0828c8e857332a40848cd68557093c736428b89760d5a141c05905e509ae1458553050505d608084f509d205d45d48bba82eb05d4772810082eb167427484f50682089c13581750a9e047406a8b5d105909ae04f810109d213d41138ef70a9e15ac04f8067013200fc2a784f509e213cc0e080d500ca053408d80d10052021c17282b9055505d6274854f09e2153408e8a431d723c84230817504d6126c5d88b9b16c62f1c083844710220cc41ad87fe9487153c08e859d09d213d41a082270a9615345f48b83172e2d7c1ad83f907da0d243fd80d516b9167659f83418202150c77a4101969a2f7c5a68bdb0b3a0d045a68b3f020203cc27a84e91752089407e854b0a9e0a145218ed300a6008c0c241018b3a2dac0298b4d175201a42a7854d0a863be408080ad024203ac04d8065063a0d5a5a7c1b7006a01c25a6c025169a3c645a74b4d8b3a04c45d4812716d92cfe0128b4c868316741a08ba101e604945bc4a43967e290a5bbc09f03c92dae02080690a9e150c5b54b3f86622ddc5be89ec86832cfc04f854f0a962dec1a04b7d840e2ee25bdcf19167d2dce0ad8e72967f00940938b448b3b16740968123174118660a181708b43024c1f2459d9722049c5c1456b8ad616722b1c31507190d0614381e485b30f041fd426b97322cfa012c54316e60094133821d04d60b64788861906c62e0216cc26b004a2ef45b9426b96e600942a182670422098c2a7854b051a0b645b980250a86099c10e8b8104d618641b5817485b32dcc012854304ce08747878f2116f500962a185a100d60b64080802506820d8c30c42d985b22e2c5cf82d9171a2e1c0c985a11d522e4c1978f4102ea3bb42b18ef08b4316845d48b7d04d605d22c7c6370b1d09ae16c826b1e36126c5d24b7d9e4218665d48619024a04cc5d3461996da04a45be45a1973e0b645c38b8d03260b645ca8b730a862dec5c58267040a3ba42d084c5098218641b4843d0bd63d1c5c94bbd9e822f325ddceef1dca09e41134b9f96e60b6427a84e90a86098c13382791e5a089a5b9c2d916e62de40928ba096e70b645b98efb173d2dce16c826b177a2dec5d48b728ac70c042b14b818a9e150c5dd4b7b85b23c8a5b9c13117022dec24d8b72977701a477c8101002e02b45dd8098977b131416c836b173d2eee04e81209767178c2bb4b9f826204d45be8ba9172d2c4e1e083f494873ca453a43379d52118216cca4302ea133c16c8337148605d45e8812f1d722f5a521c2d9098a0dac1b4812f17e50b6619b8a4309e213a416c8bbb16262f340ba8461099e3d2c5d94b1396262e7a5ddc4c516270cdc5218b1317762f347848543179e28d25ddcb130a860dac5f88bdd1e192c4e16c8337148613c42748bbb08c204bc0ba84cf17662f5c5e0844706c62c4c24d8bd297770c0419b854306d604bc5f88bbd17ae099c0c982051e862f2219bc337025a3c125cfc3e517e10cde19b854304c609e40918b9e866f04b45dd8bf107ca290c1b3836b06c62fb40ba8bef088e0a5c7a383370bca17c632f85f0867b01ac19e4337866e2f1278fc06b1e3d2fc6096812f17e13d2e2238b1494872fa452183e49e7b017c00182de9e0b03cc2a181231e222e845eec21d04cd2f0e035834094872fa41b3836b02ea290c5e18bd1899e2f425e1c543025a2fa41b38bdd14872fa41b58a4302ea2f0c1b1854317a6126c07b8a46948704b45f4836314863cf45f78f0517bd3cf607b8be906d605d479e8bc2948704b45f48bc306c6150c07b8a4317de098c13c8bde94872fa41b584e906ce13c4230812d02ea150c24d8a43088e3d325e1cbe906d62f0c7a58174978704b42a18bc504c609e45e14f5386120dd27a8c09303c13d3e0e681de97bb2fb4131827917b93d365dd8f4d04c53c7e78f83409e9b09e45dc4f4b899e2f027a4c09303c92f4e2678bd29e8f0a5c7a2c30105c12fa6097812d17e22fa47864f439dd2158c21e84c09e3f006c04c4be99e3e2fa27a0c36509893cf62a18f3c9e4709ac5cccf2317310cde24d83369e7f15ec2fe4f3d8936291a79dc1d503ae2202322c6650c8a139a794c54313fa095c51a4f1d831e00bc02e45af8c3216ba2eec64d0bb917b62e585ec979f2f0411b8bce9e0f050c7834b61809a2d82785c07100be2eae2bd858496ff08dc0d34b67879e0de41ee83ca8b9b0f7459045bd83a609ca2d2c54d039909ae07e8b3f00b62d9c117822b175223242a18a47151226fc59d850303d609ac2d281ff03fa02f40cc819d01d209cc1d185d50a46175c32d45a584d6232407e8b3f00b62d9c1158a89137e08bc59d85031752) (ReplayFast.packedGroup 6 0x7140e681d104f21284644867d0e120ae423f849b09a91a7e118877f0dca199c35b8d350cf2093c2858d930e0614fc1e986930d9a1c142ae869f0aad1b3605e86ed0ca216ec366870183d207fa36ac06700d2047a333c2310efe199c36a86e48ddb398c1d387008dab1a4c28586cd02a607a436a81fc8d3f12846c7467d80ce01a45c48ca08cef142c28386f48ceb3a545ac466784621dfc69a86670cea32642a081af1b0e335433b80f50e8a1a7c37683d71e8d19de2a086770ce219f428581d51b1e0fbc6ae4c99834a33fa618c6510b762d6233ac1af001a007c6188d870cea05b464c4c31835e023c0338069193a33c469e81b703c2352233ac06700d206d40d88c9e8ccf08c43bf8d350cce19dc33886750a16054c5ac86d58b82196c6c04667994609fc64d82310efe199c66981af001a007c0b6827f04ea061406f86ed0d3e30c436a4667835e003400f816d07a603d464c8541035e335433386cb1e8e1a3a333c1af19aa07ac0a986a9034a199a7a3c50b1b1f13fc6c74e5188021082669cc89199f06943bd4ca38aba06bc04781e104ce0a22644cccf1912041c0848cd29913333c0338c89020a328a6c9c06b04ce04026c7cf371b01361e0d78f229b0311fc28f4cff9ca21a0a618c153193233fc11b8d871862064c6c94cff9b1e33fc1038d809a7711d42104cc786620f22662ccc51906041c6634c9980ce01a464c8d3d036634fa69ac2511e4d33c6006801f02d933be69d820719e132461038c09031e33c25c4cb89040e3314677810d1921333623a86ac993700740694b8980ce01a469a8ccd021a326a333c54100d208f45c486668c7b18f43244d378c92189420f46b98d7e0eac35c4ccf80ce01a464e8d37021a333a7a1cf2d0395329e2008ca69e5b023c0f24f29801a007c0b94733894612b43994e5181ea1d1a69cc5410c11335625184af0d85329e23884209943019c0348ca11ca233540848ca69943328469c4cd18b823342793c06700d20472791c08f03c13c862b9864899a3196c28f4ca199a204346504e51820a041c6464e3d80960222270c4d909c20e7a6bdc143030d35b66b683e907e235ba6b6ce3d07da35b26bccd7b1ca20fb46bc4d7b87d20fc46bd4f1b8612384278cccc10066339266bc4ab19ad3c4623884271e1f39c428f4f0d88021092782c0991df701a47514ef983ae3a0277bc4d50ae6195a695cd2b1a5a11046844ef580560d2403941ad89360d2403985810b52175c1998335000e03dc0d64eef80760302776c5650af13ba621781729dcb04fc0da81a69da7104c767c51709f93a9e21c84b70972023274ec093030e00440324e938166034a5f6c36117d93a1612a823e9d0702740444e6d9d661742732c25d03e208fa6a7c083024133de67a885508ea26da67ac47f08e2214a66bc3ff0841187e1ff861e9953156c2ab40ff815a03fa647c2c507292fce255866097e30e345f7c4f708652fb615082ec97d3140c3244bdf8a6213ac21a4bdd83d217040fe4bdb879e0fca5ebc2cf07252f4e164839497a311c428f4bcf855a0e325e6c6510a412f260668392978f1044207802884df28441374bc581920e3a5e0c24b0aad2ef62a484d70a412eee124855697633cdc28e4bab9e6e148208ac1370229127e200849e974f003c0b64ba585320c441754601889618b43004ba18096021a5cfc04d02e504c6098812b173d04c60988cf50266353a098c131025a04d467b4b9f825e04b46924b9b8b0617925ccc10d00e12e5e01882fb05c22ecc02f4b95807e021a5c9c0b301fd2e4604984c49717027c5c3c0451d052e0e01b834f00e92e06021832100c90a9615282a309f92df609e8f1d1de605ea5bdc02b06120d3c5bcc05f175601ca5b3c26304ca09345b34b6d879e190a5b5c26516cf07c47514b6387e20dd25afc29105bd02ae05580d28b2b160c2ca4b5d86d6131a5adc367050519be14c866d86ce0baa11cc1eb047119ae1a780728cd307f42dd85cf04d9199e78a86608ccb0a64175465f804e0b5a32ec5db06860ad232ac58f0ad1193614c82828c9715b42dc41c985220b820e2c1c90aaa0712323c4ab0c11181674b842489cf1814273405d80e201742c2463f8b0a1634060429f8a921754137429d853e0a7427e405d8af6017231bc4631d4d052e2a0814a8c6b0c3474e449f8a7a127a24ec53d09390f2629f83c88847140421144258a021092100c503040107fe28181fe8407140c10141fd8a0607f228fc4ff0a3d08e62a08238879b14fc1e643cb8a7e0f2a11ec541047908ee2a0823a8a4713fc29144278a02109a20fc501083d108628084208c471954323461d8caa188a304c6650c9516c633285b08acf19342b345ef8c9a18222c6c64d0b19158632e85608baf19742f745d58bae17522e0c5d70b8116de2eb85b68b4f175c2d345938bae164a30dc61d0c35185e30e86168c0b187430245f98c3a17e2317c63f0c6918b631f862c8bef18fc2fb46258c7e18922b6c66f0ad918a6337862e8c1f19bc31445cb8b96183a2ffc5cb0bfd17862e585e0870318dc1c0460b8c6e182a2cbc6370b2d159632f85648bb7197c2ed45998cbe16622a4c66d0a91198e33585488c97198c2a446498cd21522321c6670a91139e32584e68c031924273456d8c86139a1c0c601070100262b680088ad315a400445678ace))) (q (q (ReplayFast.packedGroup 6 0xef41d746c980b21b24180830919cd1b2602c8053180a0bdc601469b86020c2470646998a2a08b435a43af999e0ebc02c805700a6002c00c8c7d1bbe391c1808699031e065c7118dab1caa08bc37781728d33016402986990d410ebe02c8053075e1a8434d83a50d331a5419282c506e21a621d7c05900ae01541d7855b1d8608c46678dc70a6a386468e85130e1d0ebe1d7805500a608bc07743af80b2014c0058019075e1bc4195848b091205cc36486d90dce056c04881e500b201546cb8d010e1f0e6c39e466983d219a2378c3af01220164029800b00321bc40b9870f05fa0c34619818d03ca315a387c6f10e1e1b4438e86e90e3e0fc40f4815b03fa16ec2e7872183b209ca378c05900a61bbc31a86e902f21c842898c928ddf121437883730ddd1c461488b96875f146c048805900ae0154029800b00323264195848b02e6079467883af181630e41cd8710875f33c43b1805700aa33cc67e839b075e182c60c4cf380ae01540cc802f1a06017c1cd857d0c160eba678c05900ae014c61f8d8b033236e264cc763012e016402b8c9907be376264cc09700ae015438d839b07be34323b1c05900ae014c17e830d187d1c4e32581fc8de312142458c988dcf1b9c0bc81d90e251b9e0ec86e68db31bc40bc87628d931b240bc86d899df335c66ac2b903f91d4e14882b28ddf1bbc0bc875299a715e42ed82b28e230764388473d8e7a1bac0bc869a999f025c1f14cc5998a37846ec843f1bc533166628e4d0882393a662c443088e395a653c4c508bd2f062a18bc09947063462c4ca184a6353a64fc09103c932760c9818f1b21326637481790e41324e02c80571923103422e4c89832637c260cc57d0bd20c0479e4bd1825604b475f4bbf89ee13ec0a640b9817202bc08d4bbb83e2092c1204b8f900e0e9c40c4b898026006c01080271cc20e422f9c5dd0be50bb61b482ec8e870a6c19d473f82920612392c24d0aad1c8e15484fc8e0b02dc06947038136019237bc2491cc91bd602a805301d11bce3288621083d1b962a18bba8cef12c433b46db8aba3a7a365c39507060b5a361c3b91d911afe27182008d2f100420f4677856211dc20f467588e219d4312842109b2138c28f8ecb040119d62df86570402136c28f4671881a19c2300c55106bd149e25f8407093910a612984bb0106072a15ec2bd059a00a2142c04b011907ee35886970cee07ec37a84290de60a1466b815b0d950a1634b867703f610a437984ab0dea1b0c2ad86210c7619cc127820704ce0a140e884d4885319cc2ad824f1b261bb217dc5030ce907ee3ba870d03de081c33986970cee156c00f81850a82093c6c98095011e019c010801d0a1e05e435f84b90986149c0e681fb0d6a14d42178b81091610a417684fd06ee0bec25f8407177e180217dc725187636fc17d8dc08d7f05e410386770d7e149e04a84c3040e1c3434b8677003e061464d80210506099c36d85270dee1dec37284bf1b651bde6838dd31b9a373c25f839b0e7d1b9603482371b8a1d0c679839b1a891b6e0348db11a8e08dc6e846bf8ab61ad429a83b9092119de34b870d0ce6093c103809500ce1afc24784b90986072c0e681d1029e19da347cdad1b86126c6e54677803e061433b87710df21ab43bb8179097e372a33bc6770a3e194432b85bb1d0e2d6436586db1cb61a3a35fc697040e1afc35380950d52130c25f8e2a8d7f1a5c103809500d61afc6f48e2109861dbc24d8e2a8d7f1a5c10380950986007c0c286bf1c561b0e25f86f68d7f05e46e446bd8ee211bc35646978d2e1af423f846b0d4d1af634b86b108c6081c240846f0ee21c8c1e28e8a8d2f1a5c289877f0d7711fc358469788c619cc35e847108fe11f435286bb0d2d1af610384630d6a19cc356847509021da439486bb897210345c746b98a261ad62ad85328d6702f410046838c863acc0fe467f8ab60ef429a411980ce01a408c432985920ca233ecde9198206cc6fc46738e1a1b1c69a8689040e1d3c07a8ccf00d2352a338c4870865199e1ff85011ce909fe00f818484eb0cc472e42079b26326c118877f0cce081c33886b503de003400f8069030a1a2c13f8d350ce619fc13a816d0d6619f405e80df03fe16e435e8f1501ea08ec6778c911a82066460c467f8d1607bc28585410cfe1afc2ae86e50d7a0f4c6c7467f80d6019c1eb867f09421b0c1ad86ba8cff0f9c28584ff0c1219fc32880bd0a42147c1d186b908f22f4c360428183fe170432d852084ff0a0413f86e50d051b0e25386c28dcb12842ab46838ce209fc13c801f030a1ad40f785411e4e19cc33e80bd0d7a0f4c33fc4ff0c863acc0ff86b28ce31bf43728d350a16150427f8703094212ec338867b1b1e1824352865117a119ee1ec83d30e5919c628585410cfe19c433d868308e2360420086510c42107c1a68d8e8e07093c033800d003e05cc0e646e58dca0a0412786ed8972155a33ecc89194208dc33e46e5849e1b3603381cb038a12e479446b787660e3234fc421057318942df420784621dfc372850b040e19446c08692840f199c35b869f193608c43bf86e51a6a19e4127850b00ce007c0348621030a1a4c23f8d810cae3a1c2b982b9029e1b340e581d104f20684650867d040e3314082810919251b3625084b90e12329c38342b99a6a19e4127806b00ce) (ReplayFast.packedGroup 6 0x1a5a7d1c5c11f453e9e30e85d0979b07a43228bcc9f4b055c7394fa389b607f27d0c10906a53e7e0b08f7e9f3b12a447f4b6b81f62dac1214f9b8a061a0a7ccc15b10813e5e307864e88cf0ffc28384669f2b07a4287856c9d8b09547624f938572080a7c8c1611ef73dec73147258a861c927c7c04901193e360b08f8b83d207f2391c2a70e45301e60385488b2712942c94f898952129c4694bdd97ba152256dcadb096612c448f4adb928212d456d45938952129c48e429f826e0a7a138c509101504562c985d5026e092c122823f01e6095408a827100da07440e54f87894e12945694add894e129456e4f85829e0732765cecb0a393e0e2818baa9da7150c0f88ed296d703ec5b54f8183d20de473a4f7f8a7a10042528f7d9d2e10827bdc1e90e1d3de632886131cb93dde0498bc29e573cac0ff81e913913dd61d38aec9ee701ac730838d071e0a6c7b8c0c50051047e035829b071600a407c811e9edf142c4fa4ab988e211cc55c4bc985a22f225e7c3a3179d3db627f8501136d3dae1d583a915e53da61bd872a8e4f0dec3934b9f973e10ea7b3c3bb1d913d962848db09ec702f47954f1d89563c727b0c0bd03fd3d6612a820a8037006c7ac4f5f8ab2155a7aec4ab15f13d6e2848afa893f129424f4f59812e2f0a7abc53d080e141c3228f469eab0b1c3384f4d816603ea7a5c70f0a453bb60ec8eec9e8f194428f4f3d84aa3af278ec4711bbd3c6e30486430ca23acc3b1851e9e1712142068f0a97ff12145ff4f0d890a1a640c2845a9e17144c22b46359d66080a2dcc5b903f9117e22f8650873f0e7c31a4eed8e0239b41394b7388f22dca508c2731422147a75fcf1b18c13a7e1018eb30c293996009817299fb33f40774e5b88e239ca72bc1db039d393e16d84489c9b1474723c509134538ae1b98aba9c330b1c21c47518ea2398a137c26f1cc538361698e0182d610e26f4ceb303fd1b461bd86d09bc7194428e4de189562cc26efcf370a453766285895c8a0b142c282822912b9373e29e89be9b630e9c5d54dab8956128c4da4cef88ca33ba33ac4ab0ce934ee2558d3a9b5313e41234c13806a304a5ccc0331731364e0158f0a984f00cc6134d8b894a3c3233fc2310cfd149e251852699af119466b4cdb889a336a381c03f0e05361e2a18d929abb15445894ba586ce2e926a7c0bd0725352e28185410c91352605e82029a8f07c41114d3b82b634ea6a0c5511a7b0e3427685349a3b18ec26a4d0d82860622683c4f908b933fe27d822699fb02ac0784cf382820602678ce211c56126c6f44ceb894612b42558ada99d311cc6744ab3956e12fc55d488b8a2e103422b463788d611fc445439f873e18da31ac39f0c6a31fa1cfc301073d22266748ab308fe2222674c48108fa230202ec02b00b902ee05d8ed0972b026c5ca4ce789fa0a74671c4150051337e13382650f57092475142ed889e0bb23c1c78319be1e740ad87aa99bf054c0ab87be8f071e043c981610f05336e27584f109ee05260a481869947167c0be437b86f60edc6514ccf8ae2148a665c39b0e810dee1bd80bd0de9328e1b9875e993f075c1394c7d8142030263bc3b707f5309e0868072980305042b2471f80661c7a39bc4330d9313dc1c9437b98020dec02c80530d92301462e46c986f61cdc3644c018612300239bc0e30e6d304e0db8074980301641bd83011c1a1cdc0718ce697ff103421946a18cae148a1bdc7370716304c1bd805500a60edc1808bff0d423002609c37b1826016402a81331995304e1c587369823069472f4c078b82080a5bec5090a411cde1bd805500a62df439b813318251cde17e805900a60f6c02a8c7318220fa41cc83f70e6d2df6180830d00b2015469481251ae5290e28f8ecb03fd1a861f6839d0e6d180e25981610406138615c842686f71384350837b0c060fea39ec18f16f9180e2ae86030602016464f830d1c01180e180860303261aba1bdc6a109c20dec02c8053003218dc6038c730c0631dc1828c6b0e7a30cc1fd855d193e290c62b4c0785fa014c02a8c13024a309a521c18d0d5d1d6e12f8c6882eb05d452146a1876e1386350837b0716138418080530eb6301617b8c5a8eb71a84071837a8d431384180809700a61a841f18c7c89c330141bd875b09c20164071869a980b0dec3ad805900a6038c62e475b812e016435083df1c8d13861b983af0eb613841bd476389b607fa350c373075e1a843ad47518ca216ec38044e189c21a861d4873689c30e2c301805900a60064639839f0e7a1a84270460380b2015c3b18dd689c30c346d4439f861a0c3c724437b86e60bd402c805700a6006c0058c0719be3014364830f19d60e7c1bd82d7085e13821bdc373180e01640298c05061e33ac671830d19d214bc1cf875b06121b2402b8cdf059e1cdc1bd875089c31a8466d439f980e328a1bdc5090a3a194432786210c0613841cf842306f60df4017813d1dda3c72651c05900a6301418683b719d1301e1808c068d43063c3504c998ada193a603c05300aa03a41db8053199e301a621c401094a1082605c40d0869300e6518c42973f1254249840d08712e5e1ff841e8e7b10bc5cf445f8b76080a22dc45f09d6116a38fc10d0dcd1c7625d808306bd1c3e32886f18b7607f2377c1610966109a373c63f00e51b6634d8c5c875f)) (q (ReplayFast.packedGroup 6 0x2fc628d81170abe1d0403f8067096e3b4c5f886f70866118c7b78bb09ee301fc03384b71da60f3c3a68bf10dee3c5c21989fd029e118c7e34e2b9c562c641e790270a06190c3298f7106e22b9a7b8c51b096e045c2af86f720220aa27b0c4a320353d5624285369e83156c5aa4f0d8946403a769c3a31ff93b1e06483bb0729397606481209b630e8c1ca4d4786ee13947b043cd879a34761678ca985921c3e56c836f155d0f36593893f095214f4585801b0a0609343878b2915ea0de47588fe915b219242a48661066218bc2e08611079a149c0798b23081a121421b814f1d46079c0fe470f9616006c126870f1fd22b6449f8b270a7a140c25486610c2240341bb84fb1cd603cc751470f8a361d7c3b084b7022e0d742af807f0dee2fc45018f1703d2142c0a7870f05512ffe12e8d4697e313dc208840f1ee20e4a3b1c15303f914a61bb838c8553148428f83a308c62fc2153c1830403117422c836905d5047e25b8f54822f12dc392401b8036047c08b833f004e004c1de8f72823f0a9c08f801b049a150c197894b126e0f3c15486f711e2142c100833f004e004c7b983a30a521482100c937065e12dc16782010866118c28f85298ca2184c72e892e8553252c2af8557096e0aa419f42a7823e3aa4804853d0a060cbc25482a7022e0cf41b28f0b1fd2347208bc24d0a8612dc16782010aae10cc294838d072a0d7c08b9018854f402408f87630952093429e8503065e2ffc2a486610b8218441538e5d163627f42858db0854f32a419f82a705360e4c05e870113e932a612684b7059e080421c814f1f1627d25ffc3cf1fd22c6c5ff89fc8ec712a4754824d0a7a140c19786f70ec63d047858ca91a3b1924330862f0c22149c58a8e5d15f932a67548f0b09520cbc1e78fe914ea2c5425b82cf0402075c25f8527086618c42318d1c8ec71bdc254824d0a7a140c2a1832f0abe155c25b833f054e0a6c769902d0c9218bc3b185271671047e49f9009023e1bdc754824d0a7a140c2a1832f09523b1c324862f1fde32a425b833d067e0d940138f0d20613fbe281853d0c86194c2a485c11652280c28581e9175607fc28f83a3017a11f45e98aae9ec33d841c94ec7a012047c12685431d8e40ac6544fd593ee0f444f24ec7a012047c37b824d16523fa45018bff8a1612dc167820103d210cc21c8463029e3c4a0a3c14702d9080627b8fee823f24fc53d8fd5023e14f428184a90a9217047c58a030a7a140c25486610c2215242e0824d065e07c48128ea3040203cc27283cd1615047e1268543205a29ec7ea811e8c6707c4126823e823f006c0eb8ec7206a40dc05e80cd0c6a09540eb84a9049a0cbc2d98633037e149c036823f03ee047c7f48b23096e2ffa81bc4a9205e3acc7c58a02a06b19a45014ec7849a07c4812823f04aa18d47635033877a3ff2763c1d71d8d40960f8824d047e093412a9024a063149c5915025817a075c254812100da40940df502f83ae09342d981bf00da0482816c55f0aae40ae25b8fe8a053056c41e50278a7e2c62812c3410ba609b2811c3c51d1140860a98f8aa03f142c7c1501d8c12173c139501b895e251a80cc4fb1d45405e2ad86e49c570b24715501587ae0f544004949895e2522809c29b067d403e25684af123d40265938b1920122524257853f0a060cbc80750118a162832807c6630c2e397457f500d87260e3405e83a31bd1402e1d38afea0130f3c58c50078a123e0a7f7c2cf072612dc00d84f908223a8c0568fef01f50aa615382a905360e4c1c680bd0746401c2508de99bd2135c26f8280a00f10e4219814f08c6400a579ce730ca2138c378467592762c740b08471095e19d405e9007055a2bca803c16108e212bc78886ef1e97136c66a4af3872a0e8c5798f4b0a12138c7395005808e0212801c45f0a4540061ea83cf15993ffe1eb83cf10253ff606483949ff725242598b32953f0e9c1d58a9e9ff30de41e44fdd82c23f72584c16102b620e2567cacf07a20f3c56b4acf96120f5456746bf9d661afa7fbc0c907253fd628b841509f9207e0b0815b107d205640a8b0907a6207a40ac3cf07ae20527f9c98f07a226927efc4f709da3f7a7f8c9ab079e26ca7f7c06b179200a414d835f022e0e4a7f6cfed0f7a0f4c4d24fed879e0f5c3dd4de989fe37a27f4cfe9079e0f5456849f993fe0f3c4fc4feb89fe2eaa7f4cad907a22c2a7f3c50915dd3f962728fda9fc70f3c3c74a9d87562a727f0c5070a122bf23f1c7e1079e1f8a7efc18308c1047e126811f1ee52ec627f8bb08ec713fc3218eb3071a0e4c1d180bd0ec63e0a508c13714213f763218fdb9d6618741008d4f08493f66738851c9faf02f43804fd5927e054c45d4fd387aa206a6f4cf830c86136c6f44fd18a0e2b8a7e7c3a915e13f360a988b49f970ea44ce4fc982ae21427cec4a51f39353e1568d4e9f8f07a47a54fc587760e3a7dfcfbf07aa0f5c3fe4fc387aa0f5c3ee4fc187b21e427dfcad307b22062673c51719cd3ef62538ac29f733ee456c8fbb87b220827dcc3d507ae200a7dbcb211f6b0f5456f4fb39f66263c1ec87bc9f670f541eb87b69f63140c5ee4faf83a63a027d6c4ef08b9351e1158d469f030f3c7c045718ae2147a7d5c1f1048d3c3e2528f0f0d2d3ea60ad8668906f05840ad88369ef33de428e4e979d2e) (ReplayFast.packedGroup 6 0x1a0e280868290730de431186151c551d2628788390802129429e864b03e214043a488ef125a14447c089348e93143c41c8401094a14f432581f903ee079c27d850102c23f6c32183cf0e961d245678bc900520afc7fb48398a1e261c4d4467587a22b52325c9170c9620e42878b25003619d24a4c53d07a225225b9c0bd1d6d26967a584209073269448b864b094a100467189270a122dcc41c4ce3934a100425289170c9605848388af49703104c67149a58c96143c5944529855a14a248bc64b135e35e448b864b0a0214f4252899d134a0de41d4898315b63fcc7e380f31cee2e027b9c50b1ee535e632589af122e192c389c8d9133a14243894bcf857e0e4a48bc64b0a1e26c2325c64b20fa402c6bc464b894a41f46bc83ab074e0e8c5e7864b079e14fc28090370a7e093448480c915b63aec1c7891701e60ddc4a45037894a0e8c28081610c863acc30e82031b163b4e05e8e7a9af335e45e7864b20fa006c7695007a03e23b2769c3cf0a7e3b4c4958ffb200d3b4e28084b320e935e65e7864b20fa12941e7853f1da612946bc4ed3a00e24ba6bcc50120e9262e1d383a3206e3b4c1f08adb0576262c19f83311af13e96252815720e53dce20084a51f492f3e4df864b049a12941e785011ee6268a350c6a10841192e83e801b1ff626ac290cb1915de10042848b73116510960b084b30a02192c1bb81610a1607a40fe85bf0b82189432d8425179e148283fc1d707de09ca7cfc50102c2190c30e8eb3040607f405e84e31f3e0e4a83ed07d1f8e03cc28783cf0a7e41dc28086610c222d5c5804e7b855a0e524c3c50f0a0226f44d083dd06f239ec4cb8adb06e6261a83ec50f16353f262528fc8a0f7142428589eea0f313fc4708bcd11e13e9623c8fa4a0ef12cc2528946a0eb05845d546a18c4a1a82738ce710a451c4e25288510e2641ce23c8fc8979b142c5e6506f82c241ba64ccc991cc541c623885091ce53c762808f1ca0df11c47e4c51d1ce339c472846338a222bd2287c6330a1e006c59046338a1e18cc593471382c23f22325c1e90e2518ce31986f7080214f428785011616192c49f4fa79f4e09b2319c50f20de18cc12a8a7b127e26cc0eb840104da173c3108d3b117541be49f8b0b080214f4280864b94062bd44d9816103d20de4288864b1f1541b644a83d11155419e30e8cd69f3305847cc450fa0ce143a835c1e90a22188a833c67f09da41a27cccf9911c1143e00d8ffb0a1d3fc630485cf193d143e287801b204e419c0798afb16222d5c1e786170cc6140c4dc4f9f855a1092287c50120ce03cc813906b1f3e24bc28789369f3f3e7c1e78ff116320584064903308020ab482f84249f3f140481386430cc23acc3088f9f13562d5c4d14f9f8a0205847c5906d16ae2bfc4fa8f9f0a2a08bc23184730a6e0f14550506d8a022c644fe8f9f0a2a08bc23184730a6e0f14553506b94ea29ac287c3cf0a1d41a606483bd071d419e1268eba8573056c15c4ffb89463fea74bc53d1d2d0ae67c582b91ca1419629f853d1265418e0b08cd599aa3942830c53f0a7a2c3282fc61d205d143e73b8b568897101c28784bf02f2112a56dc2c51d8d1c8e1b2872317851a0e0b086828b27164c56d505d854a0a0a7bfc5011efd416e23f8858a0b30cbc1ab487783ae075443b505786c60cf282ac1d509a918f60eb863ca0a714fc29e8acc9d170f141188e8aa0a3054c459504f857a10ca826c22f0a6d412e198852684830994120463983ae1352307c60f0c7121e643c88fd03b220e243cc1d703aa21e27c4c53d167516b61b1833a8acf07a475b41a7827e159c2d681a6932b103421b48dd9f12265446e50498a7e14f45834ecf881a3b3a813c53d204d2eae5de85c103fa137c26d8baaa08f411c25384a91235411e56a84b512750b4e26f81fc80ff12dc03f82d306bd41160ea81baa08707a4285820aa083074c136503f80ce01ac1ad43ed9afa0fb472a503da01208fa08bc50b0a0e282a00dc01b022e0b24167903b936640e61b8837312f940de81b83ab074a268281bc98712ff0e9c4bf503593520e9c4cd5031818a0e4a816c50b1761045e8198116a0570e342a88beea04b26ac1ee89a2822f032408b4b81934a263c73589ae822f045c76383950746006c4d9901b1382373c78684ff0c121944726884988fa11fc424427b89fe377a08bc1170abe045c25b824d01920e541c98121023613dc27d80791e2e10cc5c086f71d26039c13d823e932b12d44ca501b87aa0f3c4c6501980d2090a807c24d201200a4806c0f91d4535ae1f483f11ad535a66b483ed1c6940260fb81f900513fbe090809b01d13ade2818eb69f8f09347514a718a7e14f45384f718a7e14f44fd4bbd8cb62ef24f1c3d5079e278a4f8c5090a1627c24a4c6610c2239aa1e6c3bd046214e200dc01b0553128c4a4401b879a006c16782c91fd20aa4568836d154d0aa62818fc706e20b3c563401b8552006c7f48f7120662c6a7b8c24d1ee13f1e29f86610c2209347154f718a063dc47b9c53f0cc21844715cb5701e63aea00dc01b1d610aa671582a9059e3fa4281853d0c86194c1648bf1059e0dc454d847d0a452fc61d383ab15410aa671582a91fd23b4c5f88f7186e22b1a5f8c53d200d0aa625b801b06ba146c08b855f1ee238ac29e85030c86194c5f885090551)))) (q (q (q (ReplayFast.packedGroup 6 0x1b8426c89a48dc32bcc28f468787ba2f6a33fc503179917d6730838c8b5f0f4c304433589fe0f646ef41ad894612b444d41ab95ba2cc42588ae48353126c1a481ab0366000c0008333035216bc2fa41ab869206cc24d81ad00ea16042d485d7035603d419a467180ce071434543af852e0b7a1d0c29105f20aca140c2c9097219c200bc01706f60eec39540178dea005c370837d0e820e8405e875f00ae01540648687075e1df4284828116fa079c0f4865b0df6175411582291e7a1c5a1d7c75f0cfe08bc38b86fb0d5e04dc77643a18ebe016402a83a70efa0ebc1cc839707d633ea1bec05500a603ba04bc0a106fa0e8200bcd0b0e9a025c1f184ed00aa005c7b483bb1a5e2f1407d812b1aa11c6e1bd871a9a17342c3af83a70e812d5e07a8b569f8b03247e2501b9fae0e42685c05900ae01541bd877d075e145428986fb0e560ee43a090350ee61abc0bc901b1a1540d602c8057073a0e643b986af02f2375a817c54103d615b2814c5bb0a8207ac6a3856c98bb30ec2238c5ca0370e5c684420b83de095c105500b80b2015c02a85171f0213e4114500789721b2421c4ffd859219c21e6c55b0799383625d8e0c8d2f129434b4f17896e3c5a7a5c4b91e953db62818f6c9cd314547344bd182462f427f9c3090062017a7eec3d10c850fce09b83d707e5395e25184ad15c901de03b8e5686bb019c035835c9fb72bfc59383dd16312d9e126806916ce40627e3c09b01113e9680d8ff29f3f103c16184329f2309440904f818a2e11727b2c4a71eaf0f543894f4b882205a421a4c9d993a2a2a07cc02901f2090a0ddc1a503753c7e03280e89dbb3b744084ecd836209b2764c53f0a8228d2748c2c307060e4a518ce9114620f445104e91879e0f5450f4e778aa6048272dc8111dba0402728c08f03b9393e12b895c8cd700dc3354ba780462e9a726c33f081e0a6c21c4e2b893606a26c5c3b7072935e627b843899c731846fa81931b8932765248257141d326607c811a9793145c0fa84fc977b00b402f4881896a06fa438c86910e2095c44049b5936a30bc64e8d8496e7054c5ac41f583e607d2592c4ff1ead2a1e49f893707ba24ba4daca87136907d60fa80288d2b0dec34a4ab99b8a368c0c78c60950f06640c68c3a8e9b1d7c3a683dd0e8127be6328df9032637224dece61005203141c749b59b6a327462840af815e02c427e45c58b8a36d40cb8c50931707ac0f489c6929b142456346f38a1222a2334cfe10a3d192e12b86688b8b06540cf8c3a83c705e44a6407980f20e8c37980790746006c24685c514c601e41d185c5003612347fd89b5150e2ae44de80c9072a0ab44a3816103c640ba2e2c0790746006c2468ffb0c96262c2e2464b80f20e8c32589b51295262e4f7847108022c92325cb73003601e41d1848d1ff6262c4e08161157a11cc064864a96e701e400d83a3135e2a2a592c1611cb6136c66a45c58b8a2452531cabb07522bfa4f7c9890752268a3a4c3770e91262e03c83a31369138627081fc80f3006c03c83b70de7006c377c55d07f519de200867680f327bc03c898b0de63fec0648395055a148c32886210d2e109c377902893df11c403c46f393163fec03c89bf08e2100406483951c9a0ab4379448d858a3b241c183fb0aa212341ab4935855a3ff2246ce9107ed01760db805c80f327bc59d807913de3e247fd898b0a02270440f80c9072a0ab46c586250c3a192449a83d1124240bc531436b89da0e320f1c61d0ddd01e60f181f1049a3bec4f7898b0036032456d838f072a04843be838305a201e480783f707ca3ae41b58fdf091a01941cf8abc955315441fd41e3931627bc1198aa907ca024c1b581e3162f37d42678e2695530fdc00d4a73870627ee15f838c93df006c2ac898b07f526d600d89af8ab20fea4c5c3b70035261e1b28f1e926b29cc8178934924f14242b848398a2e11623acc4bf1c9d192e82f8e50877f144c2ac83bf1d99143e2ac83bf07f5109657883a90c95006e212801b0a1e2c82325cadb1551143e212850f0036192c59888390eb20f3c5864839874e2be23acc01b084a192c57c801b0a1e10943258b310a1226d48308ffb1f05192e212801b0c960f3c588464b884a006c32584a91289192e325853d084a006c3898afa8eaf07a441c901e8e9302f41c7471389fe3d92325c01b084a143c59a44779d0a09b2212c50f0c9613ec0f381f703f207c42128713135e2c9449d8a0102c207f42e0865b0a161d643ab8f7b0a3e0e8c23b838f071a1d2455547138c9613ec48b8713130e100429e84250c9607c4280898b11d224c45e68379124d262e0b08f7b14051c4e4c384250e25261e2878b29084b192c27d8425122f0e8c5e24425884a192c0f88917130e262c1e789fb1f2224ca4c5c64b084a245c4c381f103ce006c7fd8501177a17040fe816120ca401a4c3c917084a192c27d850f20ee251c7c48b17079e3e7a48bc425137d20e61d18b73071d1d2606682bb005110963a4864b03e2079c27d8839084a24dc4c384010a7a24bc1bc9078884b1004252853d122e0f3c83d842520de0e9c4f748398c961d24200853d03e2079c280850f1bb220e446b88d5119a262c1bc8c989073192c0f88749080214f40f385010a1e09345e48dd91072268a5e4cdd9206a3e944274987874e24ba48bc5011fb9) (ReplayFast.packedGroup 6 0xde41e5401d825e052c083801d08c61af428a8eaf08c60f1c04a84c3035206d625b903e8353007c0c381a90eaa0dc439841a9835206d462241a9838a01ac463806700d2110421f81a91a8907160e28441087e36ba0e2cded088636ca0dac44318f1052e097814b020d05c603481f10489052e047846303ca1a6435e412f820e0074231907b1115041e231812f020e3c8c083814b00d2118c0b881fb0e0e091413c83c509de1ad43b841719e5a041a0a5c08f001a01940f284631d161af2083c4630296041c047800d00ca0994745877e820f052c0da810703f6097a083c1b50296007404a806700d2099426383c5049241e40b886a71e4e06543408bfb1836041c61241b58296007c231818500d219c466f41b180ce16ac0da8bf703622fea0dac1b3036a30b20a5c01d00d2118c339814b09921be438a8247038a326c3858257183a04ac60741c580d2090c13f85550389091e00e87770a7a1c5437c801f00d2118c3b881890d12116c385824704861c1c36f84f90aaa093436284350d0a12a43a5814f07a62f7222dc45b04ae110c61e468996a2110c5a444c9803a052c3448775078b0254264801f03120f148414689812a1314785445b80d231343458c1e878b110c0b841c59dc6302a0a5c45b0d260f1403386fd04ae1a7436384b9038a072c371814f04a61a240a580f50e9d1a7612b877b034a379c0e986b0878b118c386806904861c1c2aa855307891a4e3398718878b023c006801f00ca0f140b68bde88b719cc22d87148ce7019c36086730972093c0e5445b8d5a1be423182690d261c2c12b845a8d27005404a808f1946361c03482470e0e08cc27d84ef028e2cb222dc269002a02540478ca308c604bc3b882331aa104be0478015012a328c262845a803b00740978b7e8ce313bc683427f80d2091c6d48fac825f025400a808f194619c4231812f04fd19c6289827e803b00742318b7f078f1454047800d00ca0f14826401d803a09fe3528774846f08c435a4171812a131c00f818900d631040b88c45087e1dba0b8cc370936311200ec7ab003a0f1c035907b02e208dc63d839d0d3a11d439d423780d21a4c24d812b184105c635484750ec904be04a8ca6803b1eac0978171012a007423180d30a2e0874653412f80d230240978c1482e32dfc23181710a26025413f8ca682e3144c0478067001a007c03484630d323eac11785330aa2154c0f281cb02e219c4625800d003e05cc034876d0e1a1ac4371815b182e08dc61546c180d21b02383c0690496090a360c24904851a4e0998c4e8ce3019c0e2867108ea1d9436081a50e0d19c63548671034a1a4a5bfcccd0ed116ae5fc8c2b036e311a1e3d081078e16ac3d5c09507c91a2e11b8c688b5701a460f806b210d0f1e0348c1f189a01ac638809508c6144c2d585330ab213141f18c79078e42122d5c067011e003400f84630b561a640b98c330d161d6e0f281c48d17019c5fe8c4d036a3944345819b18ad16ae289843d003e01a4231818508ba13e42d587ab040d16ae00f8185187e003483e8c4d03221d6c2d58ef08eb731340a08069183e019c5fe81b51dca2dfc11a875aa1034204352c46508de1a92843c3c70e95421624d8746a10731e42208c3ea1031a9c006801f030e30fc0c8907d82e630ca83dc095098941e6626806b18e231e424d87771e161dba83ac3b9191d41ce25b84328d930b3c3648f16a0e314f425383d90c110ae625282b89fb33f6434b506f8a8e339e23c8ce694db205c1eb8b0a8fc71f8c1eb83d314d940060648ca0960f150c51947d787aa0f643eb4675a00219d45834e0189720b54700409d839a0274043505f882205a478b4fff9ffe20741e98b06a06f14f42518feaa06b07b405f81fe9f9b0f5c3044fc78c421bc637884e3084505fe09e818f02fd3cf62858cd11f153c4642889ad02ae2362584cb091f9a24e2781c4ab1e213bb627181fc9d2f178c3034e4589561b825d9cbb3075d36e62598db88bb3178c2ec4ddf894a3a5a04dc09b06550e8601d83a08453145c114423d83d6069411e4ddb84ae3c0c1364db982c21b8232fc0110cbd3636023808c99cf056c3704cb7881a30d625b82cf0865300e25c84348eb30b3c1c641f583ea339a236c46d0eb106660cc8c03186906660cc8193031e367a0cccd8d033236ea0d4cddb1b7206a465b4ddd804e007c00c8011049a40f22f9c293066617cc15a403f807e3f1a6eac04f0719331e1bc8cc69ad7142c6c04403836e001c001859f0b0616640388c1302ce0f642558403055e34da6b4c4b70875354670384431b7934be0a1821d03092cb65968da71bf206346e44b2d965a066c0c88db4965b36440ca8d84918f231c6ea843f1bb9231e22184411c8922f645e8b2d118211944634d0b918221540b0883e99b7054c0ab89b6917b11fc238846b1179309e613895b02a623aa613c15b02ae23320a3c043028d2cb623a846f165916560868c270b2a04e2651c27f013131d6017805e878f31d41e38c7098030a5c1704bdb8056017a487c4af0956243a5e6c3b701e203a41c7822b0e0908ee0f7823a8b1317842c44b63808605cc0b68af3897210ca56ecd6b1ad126963e4879102f2206a2e3c40d0b8d0a861b082a105050d461a881be8ebf3d24263474d99b635ec21c474185fa2d8a395c29b0b591bee6008ca28dc3)) (q (ReplayFast.packedGroup 6 0x3324217810d1a1e19ac5cd81c88bb3010c6208d7b028606146238c7918f610f43818173082e10bc2678c971a4e00de1a7803705ee0a440e485d9056931ee6208b4501b2036c58b4c7998f234a40728d1a98f334bc06d8e2d024e35ca639cd71069e32b2638c24b047d2dbe2848f6e80eb0d241ba8b6f00e91e060ec81d70f0131ae1d9839498d339841c94c4f989e0e741cc8e2c989f38bc1cd8e34988331046bd4c4b89ee0e42620cc410286312c0c34c4d965a0e425c4c05301aa03445c48028856f00ec15b4c4b8086312a620cc4102862d8e0218173081a2d8a625c1431e01311e0a1888b02e5311641f81d710fd31060218143059205ca61fc3d51f8130f62a08a488fd31fa43ec4c319862147261cce431bd6126c71d4c3787d20fb2619cf9910ae05660ab8158985f3b840d14c2b872e0e646904c2989760d7a612d077128612a459846678962199a610c14f16b11d0e1b287428dcb1b942304c1f8eb213dc78b4c1d8776323a385c4750e15306e29f854112c1305e07a823a982b14042558d38982714046ef4c0f83b23ea2604c50b14852ff627f8f1a97f70a641c64bf9890e302a075c23301d52fde25189be97eb12946734bef89561c2a5c0cf4b209d1fa65c087e897bf393c4b44bdd94420f5c3e9423b84ae08ea5d5c4710dc12e0612b87ce8e5313e43944b7f83d6056c4a44b5f935a1efc09b897496a3128c4164b4f8a1627b24a8c3ab12a102d605a80d2969314445074b2d8186032c01441f581a207d231cc4af0c7106ee25481ba948b0f44663407784a201da03cc41700f112361d9848c8ecb0eec3b245ab80d616aa07cc24d01f127be12781cc9293129466a49178a062eaa377c3b70ddd23de2549062918f140c83547ab83e63fd22b1c04d1d8109f62b183fa84ef09dc13e85568d5b13b467f44c38d5a0bf426146ad8d5a0c141868c6a8d5b1ab471c43f5876a15641fa47a1819a03145c0477b8a461944310865309fe37a46a784dc8eeb0eec5e94771a0b20f222bac3bd0ae91dbe1eb86428edb0cb4326832a8ed308bc2b2476581960b2c1c8475d830605323aac3b5135d02ae38280ab071d1d2e15d838c8e8b0edc5e2473b9dee147a2cfc40d1e2d166625d8bc084df12bc321410584ae08ec082826e8acb12248114403895e41120b2cb39097e2cea01ac18d027a06dc01a859f0806160c2cc8565169e304c0b281ed07b212b405f8eb68e6b12942598900889711bc22547319f26335a397c15b1f2634ea396c3d70f411ca60a482268df7050437d4719807e039a38ac50b0e1b13fc79c470b82b61be2383c54103de19122c4c0370566162403946f98a0619242a486250b821be237ec4b302c218842dd86f99dda1082270c1eb09c11b9615282ea87d7157437242df87d60e5c16f8e970759137632184dd083d1b8e25884a7166502b605680fa8dbf011c04346c7978e10da362c2d107251b0626e8e728d7b094c08d46bb82b622ca35ac4ab16411ac61248286844b13b427d82248d5b130c1848c728d5312e421c46a789da3b52352c25320191a7674a90208b8b13b47fb85c51366194431082ad1a3a2c8425584710d16109a349c2cf0e1d1a2e0ad88ba8b8b145c50184ed122e398a2cdc4bb0035158e2a88356844713e4275822282f7094414440dd82f603742b18bf50b8a166c069468985ea2d2a2f9c4bf119105fe0bf802f0be51a1618c84531d3a0bc22b1c563190d16ae1b285aa83930bdc0e442ed85320bb22e2c68502f71714641400180be00040c0406183260184000817a8d0b02cc6428123190d1a060f98fdf1fe901860c980608ce70bdc5af467182863ba210dc21b1cc213f22f9cef300c117160928c868b57014c04f80988b37321c02d80f10426049c64640dd81ba322a2b1c1250ac6320a2c7c3150485158e06c8c8a85db0c4c17644c9a08239b43b144c7871e2f1407f44c385ee0c04636445b87e2354a1e5ca85148a095c50543c794122a0412b8a40878b2414478825711ed0a7e22a818a833b0d142f9419b8b1e166a0cbc369050506460c88da71b92063c63241918336065c0c88c2e833736140ce8c3a833317144f7419592b223a40b089fe829706640cd814b032a06640cd814b185909fe51789f504ae29aa12fc847106e21ea0cdc199033606740c88c38832b06546144247813e090e0228064846f129c4a4400d8d760032103c4c5111507762a0853d0e1107167318eb51cbd06c61648bef0d6d00861d98bd2803f007c39783cf0e59007e1e883d50e8900761d9838e801b00340e2801d0e6a0dc43ae401d801a01ac03383591d620b143b484730e51003600e809500420034141401580ce15442a981cc801b0254010801d05d63d045aa80670aa2118c1dc907b0a2614dc2a9801d012a0054047800d003e08bc0f28ca3039611640b686b10d8e13dc10385630361071600e809500421dfc17583bf050506a61248efa833f12bc77c413187ae0a7a00ec01d011e1dfc0d482370262079436641318d6204c40d4808f03ba06740cf800d003e01a40b681c51b2234fc10b812b1a0108de098851508c6154c76f4207811e07940a541c5811e003400f81dd02da052a098c7ab0352326c0348265026106a623186990352081c35c81fa8353118c34c80690d82337c27782368297065c0cf819d1b0504be25c86da820f) (ReplayFast.packedGroup 6 0x8040c18d1b881a0b5465d420785d6081a584c40d0a2e2c2400b83691921345664a84631816103421980510a2e05b476c8d1488771e8479a400f801e0b542b1843a9a2b2c24100456388c63e7c006843309ee13c427585629a0f0b2476340d1801a118c0c380d10ed5221e1c384fc910b22141d38886830f13e40c3443b801a118c21d843505aa1daa0c3c4eb030e089a67fc00d08c63e7c1678737086610443d041879612061a67dcf63148133e615d873899ab094472e4a9f953e2aaa666c829128a01bc56f4ccb80960482664c78307ae22225b5c01b16d505d60ba8edc998f03d411b4cbd87aa26ca65dc6f50ee53106165832d00820e52193cc41064d0206040835e995b04041088b3e9957329c1c7838d057e1e82653c3830dea1e841688394882710542094ca589ee1de41c7441389ee104c3d0838e97f7145c1008f8107062fea651cdd5071d158e2b18392992b11c464a46b184ba1ac264dc4ad1909325e1ea8adb112d325623f88c299270e9c4524c8d8e262292645c51708b23e04643c2e90989320e23f84a3117d2f261eb89828fd72f243f587ec98f7285c55e4c79876e31ca50bcab5131212ac673888e9427285c1ea8a1282f715740bd4c738242046c3818eeb01d131a650d825713bd31361e88a9097df0ab405e8db097a31bd41c74bc987a60f6454747eb87a21faa3e8c7d107ae285a3f7c7ef07b20f5c54847ef8fde0f543f54ab18956128c5584a93895a12ac5494bc7978e0d241a28cba978f383c1a78cbc97031c0405e8ca096cb0ab4596cd470cfd27ee4bf8982937b0f3c4c0497d93060f544be468d84a61a32372c4f709f61b92493c0bb0235242e284870c8017002c6344839801631322b1c00b0ac51e860058b2c83eb002c0fa477d80162e023bcc00b0f411b1e00586c68ee7002c5e4476b80162f1a2fac00b0be91d9e005903c81f3002c07c473b8016403a39cc00b13791c9e0059008857b002c15e471b80163c1238bc00b1d19026600580988053002c01446f580163982375c137193d1ba609b87208dbb11d45f746d783de2f4411d45b982b60ffc0f48f950b711abe12b8e808263095c09846959b72242a348d06f17dd1a3625d808303990a1629e8aba811b02341428047072511b60378b64880f124c21a437d8a7e39e2114c00b00ce00a473089fa802f060c41c400b802e002c1188c7a80a7101c2364017802e014c1be84630d5e31e4005822b0d2a1a34375869104521aae0f486a3817a290a1bec0530d560df4639869486fb002c1be86f504561a5405e868d0d22142c0f48c830d4611c452146d39c2e37142238e268da312c464246af80a61aaa287c55d04a20a32029c50f00a61c9a1bdc4a304f5014e287871b0a1e142400b800b00a631e45e6822b017a0dec36886e903d211fc521450f802e002c230c55d05b108a61e086f482e712fc31c405588d60152048c4b91cfd016671b8dd3088638ca02bc2571d9a397a005c6af00ae1c5c0ec847f00161dcc02a877880af31ec287822f0ef901562838c8680173da428785170016121c649400b98f6143c02a822f0e2e002c3b386a308fe07642b885090e71002e38b86af03b21abc63d850f00aa08bc38b800b0dba056c13685cf003318842dd8eed1a75002e02b80530122079400c800b02e61abc0a584630e2e1abc02a84ab19ce249c36940558d5e1c5c0ec80570a1e145c02c805504aa08a427c8461097a3da4805848708c631ec117876b0dba1b5c36984ab0e751dae287805900aa095400c800b1ed2402c24381730122079400b83c10ed6056c6cb8d011996366a39dc5090e75143e2878f68990f128c25f873a990b14fc7ee4c4f989e3492641c05900a60ca61dd83288a1f31ec119850f002d30260f48c0898f73da402a8053077603ba63cc05300aa3da41e080ee98e70ecc00b4c47873a34ca5ffcc4f1a452e4e5c98bff1d251bae284850b0dd52e8e283850b10c52e6e1b9837114252e266c8852f1b351cde25b82cf0e6d2e0e24582c9077240ac29845758a2a15d2307c44b0c1e13525b1c4ed07723b52584c411028610d2446c04100c922265848f108d0b0a2c5b44671893637ca30cd02513651766660810d1acd1136226847111111136674888908ea223210dc3f11afd06160218143188201940498d7b030a1a143328b62830b010c62080651722050c0218c41030a01946bd843d01262d143818c470ce21764226821b17062e2430c84cf1a1d186630c84cf19292e2664b86191a4d2e0e17e8125073604cc17185e70bfa2e241ba8b8318e52e261d183e707be32ac30c8d6c9707133c1ba8d5f069e329210dc0431af6050c0c28c470bb211345c1821b1a5911361d180431882050c0c280650ce2023c5c4421b970631045a2821b024e133c6888d2f1bf9086e0218c4100ca35ec029808f02860614623844d0a2e33ec5d1821a970731045a281251aee133c6b045d9970617640218c4100ca2e6c09985a11ae92e6e09285d89707010c0a181851af6311c33885d9188235ec0a1843d168a1c0c5cd8b83024a133c6564b839882010c0328d7b087a176430c8125026616846b74619839200dc2f284170b0618640d78b829737010c0b98417173604946524b9b806e04946af45d9808631046bd8143030a311c21e8b450e0631e463d85d919f2325468a80e102e6))) (q (q (ReplayFast.packedGroup 6 0x34a649d836d123d324e7c68c9292e7128c32147cd80361f3449f495f83de257a47ec9731f1a23f2693c00f1f7e33ac38a49918f7e41c44c845279f6618221a3c3470a4d34960a7868c9a470f5438a4cff8f5e1dbc4ac4cad89523f325dfcbbf0de932964f98db911cd2cb60878c9e8ff334943fc441d9ef60ab420e8b2c979f0bbc151838c971b140c8384b498a0640ba160c5091691063e26b818e802f105400b4219881e0b0205ac21901692dd61c18bce8ee3048c5c6812517522dd2360c3cf0ee11a96281902889bb140426e411587ae04520fcc1f90d49063e2a286c082ff063c0bf44c78176131a64bc5031f290bee2a082fa8ecf40643b340538a1a014a471c62109fe36e4200869711ce238c15685092051324e02b8a3c940b003c5028db911d9323625584a3140923d612b88f491ef07a447b4b658a4619442dd86210a7a10045b28696931b0f4c4c64c8b96960d5a33ac6750d2e3eda641c38909f92b2e007870c94db27b41ec87ce946f20a41e98b108fb31f641e98a34939729b41e783d3104123a63f283d314dd22861e98714912f1b1c1b98a3691231e7c1eb88e890c72dbc386481d87a60f6456647fda02a20741ec8ad48f2b13fc321870d0c3a1364284850b083e27ca22ecbc51d8e3294276831508b91d5e06486bc8e272b6c4c88275134d003e0078c948c6f150429e89ca8bf30f644144147992e22d2007c1471a0e003a13ec5510aa6071a113c1c11d05051e1138147001e146c23181b119ed089e1138463028e003c13e847f08e206c4656427d87660b141918ea904f911ae3fe83d91595089e0a3847f001e324423880d109fe118c0d88861190622fc3c985670eae324c3308663017a0ddc44b86110bf231ac45682ad06623e8473541b187662aa40d84147828e26fc251853d0f2a33fc7d9847f10a21c4c426414788fe11ac00780d108c6089c6468cff0c6e051c4314227991a118c00782c9081a10dc0a7811f05023c3423f8c8b001e0b2423f80d108c6224442f8227116d2246007847f0eea02f427f891704060e9c759889119362282646c0d1001e11c4462847f191a348c8308c9310c1348e23884a316653236068800f08e2231423f8ceb117e22d429e8c8c99ff12dc67f4c8b823e1e3a462cc8b1f7d218e1648863118a089e29e82268f1f348c3c7878a9a4b0f3c3fd478f87a21e3a691c3d907a6224a690ca451355089e27f8549203e07a42e083a3044e07f268dc50b206d322e64587bf07ae26b2645cd150776323c05e875119162e3a68ac9ff07ae1f2a649d01f0746324c2b34cad8f260f6444b479588e211fc3ca8cac996f0e9c57d4cad88e211fc656880f116932b60688b6f08e2326681b8b32992702f46474c8b87ae2c0e1e98b02901f0f3c1eb880e8e970eec1c783bb0e961e82626cb591f16272261fcf8716392fee27b90310ed51f366088a3a8f8b1f1425387cc910f221c5044b0992460f5449f4ae19ef625ca551ca6504ae28a2424c84907ae0f644f24a81987e22541eb878a9133226447584a511d9226625484b314091cd639a8f9d14f922162548b3290931f141ea87c8903b405440e4795992622d231bc79507b222622b1c3d91fa5003e00786368877094c64c4207859e081a007c00d08fa003c54084b908c63d2c2068c031f3e380437a843b029e21245708f7b08fe2212007c47d142e003c23e8463142e32dc2b18b08801f003c5fd45638ac631345514b099612142c23e8a8f050a11fc4428fea97f7118c23e8a17196e1fac5fd4c0b817a3cd25fdc47d1612245423e898908fa0a1427f8a8f0a921704810888e961311f457041438286241c2538912828712a425a8a96801f10340068463076e2c243a28f9f1816003c2768739028608021fcc5a107f12c261db8aa8847b03d411e47fd901e0f443fe4acb87a62b2a48ec91d07aa24e2511ca3707aa288a570c0d120b52a3e25184af12252a0628d844c910f2a04599894514821b1e0d281c4885b10b444346a78a8214f447a42c1858241ca026c049009a04822b1c3d5079e11f45474431818a033436342a78586346a113c14f1a39081e23184b70e6e35a40628562828f128c2568ae081a3325423180d1028e18dc01082c907661adc68e86a709f60cb40c280d501be089a0a3cc9501a20edc206800d08c6081c153877505921adc06581470de90a9e25c840d08c60a9c5fd843116c20e52103c00d08c63ff47cf800f040e2c245b5c6f50875051e0c18c8a81a332b45b58637192a034406f877481a332b468a8b6b0c6e32540c282c9077603443538ed7028e1dd406a86ac9a3b10dc27b838c8efb12e43be4cad992a2dac31b82c908c632b268acc9508c62dac31b82c9086e13dc1dd838c81a3118c25c816b01a210ca648c53d119118de23e863696d732545b582c908c63244656c3bb06593246231840d086e145c0c28b7d9922321c22c4327864e10da5b5cc95081a145c006846316d612e47a58c0308663e7c16782011a36061419f8cac854f103428b800d08c610d44ca854d05aa0b0c1538cba96d734742318c951a2a10c40a784b70aaa12842068517174e3b64100818316c205b402483950746409c5b581211a422df44244d2188fa1fba5bec4ff0c86194c17d8b7d145d2dae37b8b6a9a3b325423189950586325468a8463132a15342068517001a) (ReplayFast.packedGroup 6 0x34cc10680a9027e059c0cd80c08013142c007851f0ca614f427f81bd052a03ac00481ef1b561efc32183d3134d07be285800f0a3e19442dd853d0e0202f444c846b183a285c1d4880707a62baa004c00f04ea06f414a80eb0746142c28f86510c42193c29e84ff094a3c3c0048529055a079c0f7838d072a0e0c20e81f70e2a12641e988d71ee6213a24cc50b0a3e196c2ea879d03ae34e220ec7b111422582075c3a30a16146c06480eb072a285c15683a91e1e2bea14ac3a30a16003c28f86510b76194c29e84ff052a1f7c3ed8c8f017a1c046d58fed0c850a561d1850b001e147c32886210a7a03241ca82ad1e1e1f8c16284a30cea1c320dec00f0a7a10743a48ffb0e2a28dc20e87491ff60a541db850b04ea003c28f86570ae619442dd85b10a7a221c0de867f137106f6064824d02422514036863903ae12640de4749883a0a5428d87070a161c4e51b90368e0f032407586c0883b0a541db850b04ea003c28f86510b761884327853d0a3613fc25284011fb23f24294867f055a079c1c68395070603243a481f70e2a08cc0ef87831bea0f4c0eb88d683ef03241258efb03ee1e8214ac50b04ea003c28f865b0baa14f420e8ffb0e2a0a54383871311b62d7c64f4713918a285c285851f0cb6175432885bb0e020dcc40c8b2d12711c1e14a853d04ea10747fd800f0e2a006c3838adb142e225c1b98938852b10740078873001e006c14a441d8a16003c28f86530a7a13fc20e88751b5626b44cf87130ede1efa389c50b0a3e1944309871314dd21d6285800f0a3e19442dd8701017a107429e88751a4e307450b84a30a163e0c1b988e996062062067c25b019e083243ac50b0a3e19442dd853d1702128c7db8f82883b142c28f86510b7614f47ec841d10ea3fb478e48758a163f240a7853d0a3e19442dd8fd9083a0ab4310868d1d8e285c1b98d2e90e714f428584a51f92332438a42958a7a129414a87148e9314f438a850b0a3e1944310864f09fe14a45b281ef0f620f4c4b0467f8e021d2433f47b597921ed23edc7e300123fb43ed47e38fc62a7457847e387522ad23efc50b0a3e19443ef80091f661f6a3efc4ff171e26445c68ad3074e2b0a3edc53d094a1c52383ca230d8e247214ac50b0a3e194427f84011fb22d941568ff706ee1c1c4b183cf12c109d614a87e304ea146c119800f11d20edc29e850b09fe147c32886530b761f6c3ef84a30e1a21cc1d4887490e7077c6fa8873096e0b3c1af8b691d7d21ce251887312be07541e988fa8fbf23a41db850b0a3e19443ed875911ea0ea44b787df171a29623acc1b520be329c3ac48f58a16147c329865109fe128c47a895f20e20f4c52d495f8fba32143f048f5894614f481648e98eea02f429e850b0a3e19442dd84a312be1c323f2c33106a51f6e2dd896b0fb63e2c5c6814f183e292a39ac2a106491b3e12581f6852b1f8c13a82948a5314f4200841f0a5215b214ac00f0d9e142c1db8295017a0e541568f0f14d2294447483a9206d0a56285851f0ca216ec29e84ff052a1c0425287b311ea1822367c50b001e147c32885bb076e14f427f87e5017a1b3c39a860912bf1c043d988f587a625c23f2c51f0ca230741ca82ad1e1e25d43f28b8d14bd1b3e285851f0ca216ec05e86cf052a092c4af88f48d9f142c28f86510b760edc05e80cb052a3c3c47a82ad03d2257c1c686cf03ee1bd2526c53d195925ce25186088fc709d400787e291fb2da467e47e38fc6142c47cc53d1133128c38641f783ee0e060568ea284eb09d433b838090eb25bc47c902110e919de33b86cb8aa631da1c0c00f04ea032428d80eb0d820e0436583a9142d1b2e28580c90a3603ac360851d0ca218842dd88988d83094c090807d19421d141db86ca81d70f040758e930236154c1fd467781920edc3ba811b072a3a4c16a8fef1e3d09d6285800f0cee299c13a8f468cef003c28589730cee03243608a4f11fa1b240a78ae091fb0dbc52e46c1801e142c28e86510c26032447e82cf096e1b247fb814f06ee3dec4b8896f07ba1b0247ec3730a7a29347b28a4a8cef003c285851d0ca216ec31089731822293c53b8c430cee053c52e868d11f93046007850b12e629be1b98a1692e7378c13acec7055a1884309869715b6341c52f8a7714d209d453748f78a7a218a3d2c7951da62ff232ac50b0a7a1c322b4c53d124a1e941e98972870325bc47c88f714d10a5638089748013142c28f86510b761c0479e803903d214f427f84a508023c3c0a886550e2a191481a8b8d07a60a542b48009070217841d482b2977f128c38a46558072147c328853d09fe100478781510c8a029c14a86551ddd05de27d8bbf02ee3d64638495f83d2257a47ac51f0ca214f427f84011e1e19141568c1080af3e2c00780571a66408447a4057907a015c43648bf917e40844a04d4f895622fa6a3c15b1f15351643088331b72210a68ac5230ca614f427f8cff04f634546a2885f1a5a1e126a2c401094a056c3504d3f829e02f43644d3984b609b2699c50b1f1615c40c690428313009c0c448738f1241c44394c1186ee1ada1f7c3ef0e4121164188c111089031606680c50ed525de0bc89769a5f260c33b898e9a5b0f5c13d4899913221ec47f902112e922666218837906e097c0ab88d09123003c27f88990c1234544488db919fd)) (q (ReplayFast.packedGroup 6 0x22ba11dc93b0d92247c3ba841c82ef29e43648a610eea0db452a40cf8a1605dc0078105001226fc0f48f3d148602f4067823b04ae20941db839520c22c3415683d31ff61e5212bc1e9001e142c52180bd0a3e194427f8db90f5a0edc79a8395126641941bb82ad07a6191420d8794847708ec007850b0a3e19442dd8653117e003c27f8db900f2247c49985931909033e004810502ee26fc11d81e9001e142c52180bd0a3e196c2ea80cf0036095c41289410dd62c7212bc00f1b7224ec60e8373122508ee285800f0a3e19442dd85c90c9e170c32d85d500ad033e0048105137e05dc2c9823b0036033a11dc593001e3cf4285851f0cb6175432885c90b76324c007893b123e1a9c6914177801205dc53e419b8a3e1944329862109b905de00481051202003c6dc89be8217019c7a1410584ae00244df810503d2142c00787590746290c69f8f7a820b00240cd825706fe142c007851f0c9e170c32885c90c4226fc0f48a43017a194c79e814f0a3613fc60e849f09320edc79a839506ee0ab416884d10c8a05dc63d810b0816106c57c8a3d07520412085c3d3021608ec519417789f6092c77d8176893326fc0f4850b001e147c32885c91486146c24c8c7b1ed604141b98a388933142c00789bf1ffe15a42558499163915a60078715050a3dac2b48373163915a60078f3d029e166400a81e90a16147c32785c30ca2188432984bb09ba1dec156808102ed127e007850b0a3e19442dd88251a8e1e5a1bfc9bf14fa142c007851f0ca216ec6a3887c84af0dfc2858257001e147c32885bb001226fc38080bd1e7a053c0f4819b0c9e170c2e4865309fe0edc79a8395055a127c16a84a9103a134438a8733095a05dc5668c171449134629f8ec90e8e05da254c8011936204a24fc50b001e147c32886210ca613fc24f881d19d6102e007840b0f29127e40088250da2204a1bfc37f04ae00240cd850b001e12b44008ad509331344508437f801e00244df8f3d029e142c28f86510b761c0405e837f0972125c24c8ad506e62a5a24cc00f001226fc79e814f0a16147c32885bb0e0202f41bf84b9092e066c41683d90e2a1074593449787760b246258438883b0db4142440b89ba41821bfc19b0012095c67580cf8a16003c28f86590c36033c4008ad5158a04dc1d386871599033e4df850b001e147c32984ff190a193c2e181e9019e2bb212bc19b00121f9c53083d9095a142c0078a710e19066e004850b001e147c32885bb03362e044df419b833619dc1bf819b84ae002420584b90a16003c28f865b0baa194c12989bf1e7a053c6ed8ae7095a146c27f8c85160e066a205c00915ce0024285800f0a3e194c27f86e3190a2c6212bc00904ae29e433b800904ae29e41bfc51b0e0d095e004837104ae298219fc6c9059e417c13ac16b0015095e0048adb06e629520e7cd25188506f6254827a834f0f641e887e080730cc401c40a986fe00e60d3849e8013142c28d800901520e8c01c81bd039e083625b87590cee0b3c10641cf8a7a003c0e789fb15b63fb444c41bd807202a4004850b001e095c33b81bc84af003c29e81cf13f6341c7d98bbe839f0eac7e5403981520e8c004800f1e7a053c60f800f04ea0024054803904ae142c28f86510b761c0405e8f3d029e07a432d85d50c9e170c329853d09fe008425187150fd60cfc1d481cf0ad10cfe25c83a3072a0b54010838f0a161fac1d48c770aa600546ed8177145d095e285851f0ca216ec38080bd04ae1dd410542578a16147c32986510a7a13fc2539071190a1c541ea880c8417082c1d583a91581082e54683a7152100e60078f3d029e02a41d18009183e09d405480090cee0e8c007853d067e3c3400d87150a16147c32885bb0e023cf401c81e90c9e170c2e4853d09fe2f141bb8a31164a191412b823b1cbe082c2058d3301461bea19fc00f0746142c28f86511e7a053c25c865b0baa094c6ed85bb0e0202f40f4864f0b8614f45e283951e4e0b540bb8a3111310a5628d849284b7317c633849b189107be2538334839f142c0eb825b0ae1059e3818b8b039d02a6004800f0a3602a40b383b70cee07bc25b82cf0eb2083611988fd06bd07be28581bd8a3e06f432841c58f6e0f443dd41bd89fe1f0c838899882cf02a4004850b04ea059c7f6903682cf059c16784b70a16003c28f865b0baa19442e485b101921b240a7835f0e3a01b400d884503b2128c13681bf04ae233a0b3c4a30a16003c29e8fa50e1903ae2498f4a815300242858275001e147c32d85d50c9e170c32885c90b7614f428d84ff03d23cf4380814f017a1b2405483b70cee3cd4010867f072a3a4419f82d501d63e0c3f5810320e20f4c087867b0dae287c64f81771231040e1b7880281d7125c1198e1e815300240548d1b0a16003c28f86510b761c0405e8f3d029e1b247dc40a98a1609d4007851f0ca216ec38080bd00123cf40a786c9082e146c08180a91a36059c07585430036066e25c855f1cfd059e13a850b001e147c32885bb0e0202f479e814f0d92105c08180a91a36151c68385c90a7a059c00d819b1eae1f320cdcb9b1441059e285800f0a3e19442dd8701017a3cf40a786c9082e040c0548d1b0a3612e4518855f0e4903ae50e83d5145902a679e850b0a3e19442dd8701007207a432785c30b921b1c12b823b038a) (ReplayFast.packedGroup 6 0x1ef44c79071137d0dee2858f0d15023244386436d90a21e443f68894861f1f5c11d89d704761f5c00784ff0a16147c328830f0f9a0db41d582850fde18221b6c00f0a16147c32884ff0ac61fea187c30f0fae12b424c850b06de0a146c7423b8fae0db41bd823b13c90dee1b687d70f5a0dec3f083730fb51f861b984a3152d0dee285836d0fae2b547dc903686db003c3eb87e106da0dea3f0c4ad0f5a1f5c1b787db850a1fbc80f47ada0721f6a1b6c4ad06da1eb23edc7d70fc2263a187c7d7001e0c3c5408285110612b43ed47ed971a22da3f3c50b1d9640823f0c36f2072260a3efc1532042212448b47dd91ba3ecc6e7827a8fb709ec38a885f075621623ebc6ef00111f560ea88568fa726241b789988f9b128c2568a9707562b523e4cdd90e191f1e25483a90fd51f163f683a910091a1e329865109fe32148388aa507522bb22b1d0530d0e18221a3c3470ac51efe27f90530c111b0625684af0d82241a3ddc7bb075625fa3ddc99d0752260a3d6c2850fde09ea1a9c3d906a51e9e0a98f3c886f124c21b47a58fae2f723d1c4af095a23ca3b7c76f18891d6e2518d4e829b053427e408f80ce023c3ad414d829a1bd23cac34f068a32ca3b7c1d90edd1dee23a8942844f012411347078e0e41b23b7c1d512051d264378475147d1d1e05e800a8e6b35ac7cb844a85430a841914707879e0f54449470183ae20d2203c6f51e69008679a802109ee101a33dc80f11d118f6257863c8ae319ec2b846fb89463782375d0670c8518162808604893b132c24e46d98a12141c57b46d789b219fa363c73506ad1b061d5891a854b0a9474d905c8d37110421f8dcc8b6b16d4591409d813a071a338ce590ce11a3e2ac85348d0f0f4c1eb8ac88cff14047be45cd8b9a2c4233ac4bf165d16d658a83dd15f916765948b1b07ba2c0212dc25b0d1d0c2e09181250b3a2ea42da406f80de2202183c67506160c1a33dc309060237fa33ac307060a0c34637430f86e60dbc44a4307861e0c1c1848c7e8ce32a641b88aac8b93172461d4659881a3b3c2a684328c8b0e340da86f48887191422084431c3919166e0843f1b95186e70a834f198117261808dc0861f38fc1878c6c84b717240c9825a8b9337943388dfa81bb00b401580dc8ae3315417b8c568ad31b6434d8c0489bb01ac1ac44d1836a0b3c5fd44a9957e0f4c3fb400b80161b22253ce3d093f16841fb420b841612661ea8fba8417151c10587f91a5a0f4c564400b836a0b3c25b8e9106be0124005905f010a024c5e18eb0838b07141ec898c883b10741ec83d10f4d10763d183d31231106e20d83d907a21f5220dca1f07a61f4a1f9c5091fce0f4c1e887f6834f069c52d83d30fb909663e183d31355083606486c0834b0f4c1e887fa832b206c1e98b04826b1e441e988aa820b14241d38bb080af12b44f440098012015c50640cf819e19dc02b8009019e146c3838a05137d033e02b8009019e27a45008adb06e62772067c00900ae0dc45004057819e002402b86770a360edc1068a6d001e2dbc47c40cf819e002450440cf8012003c09a80cf0ca218840828c42826b2dbc0078009026a015c1db851b0e0e151c27f851f1e1e194432782ad0c420e541c6852909f60e0c0fb87d903d6257209ac009001e015c1db853d191a1c3428487a512a9015e09a805700120fcc0ca813500ae14f400780090a4619442dd854709fe069412c840b88360f5c1e787c686ff06d43648f170186032c3b542598192006c364814f04b20f3c4ac8b59138d09664ab823996b227120d2c1b5059e19442dd865320be095c13a87a1017a103c78b814f040633fa0cac13500ae00241f9837f026a002429e800f0a46194432786531122006c0ca81a5081506562a383cf13f2065473841a58b9210744ad88eb1392069412c8238883b238c4ab440b93a2238c4a7437f826a015c004800f06fe0fce1f9840b08371f241e989f688170f3c1eb87c707e72b6c4eb437f8a8e400468a41b983aa06ea09ac00900ae04d429e800f0372275c08f8117113109d613a900684af0b3c38e4135801214f4007813504ae27fc25289f10e19095e1d388f7094a27ca09ac0090a7a003c646827a80af002402b81351092341c12b89e506f70dbc4ec425787aa08ee1b989d48373003c0bbc53d06f504d60078009026a05dc4f283a713c105de29e84a710c504d6007800900ae05dc29e827b0a46129c3e286590cb6273c4f2861b0baa0fcc09a8ebc82ef14f468389d706f5015e00480570287278c7ea4105984e351202bc00900ae14f400784ff0c86194c28f827b1bb20e8c3d240cf8a3e14246528dd880af129425389e68013033c004850b001e26fc28f81e91486194405e85bb1f16053c3648009001e0414285851f0ca6015c06784ff0cee20742544105820a015c067851b076e0832082c1051e1a003c813871480af050c0048105137e142c007851f0ca216ec32d85d50c9e170c2e480571202408443e4143801204144df850b001e147c32885bb1f16053c0f48a43017a033c00d81430d921ff20a1c009020a033c4df850b001e147c0f48a43017a19442dd8f8b029e006c0bb823b028612d40dc86c9001e411c50888008287128436484971a52050a11dc50b0012003c28f86510b7626fc08280cf03d2290c05e8f8b029e1c5411d90210a7e))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c18782790192103c1ca430f80360c3a207c3a304f209341fc42798f8e0fcc13c851e841713fc321870d1d66136c28488a9125e1d8c4d140cf80423c34206800f0a46194432985bb04163b2420784390aa231dc067440f801e01dc010840d1e1a082c76485230ca216ec32982d50586033c1db840f0a960fea207c3b7030e32ec04a83e507ed082e0078077002a00842068f0d0a46196c2ea85170a8607c4767902704f6103c21c855118ee006c105440f8a86320c1c3840f049a0fe400d440f83be1fac0d3841d038a075c64f836f19c2366c08781530f150fe6253812086db024c5c886e48207076438040eb895a248a010c0211a0e040a067c4ff04f628c47d280cf16e61c1a010c51b002a040c010855f01d612e41298493086903ae28d8021002a003c0818fe10a3e19440758ec909fe3c341a3cfe90c1103ae075801a8043040c28d802081d72d9c3ee82d5058603ac21d402181920edc1ca8347094e12e401043479cee0fea063c0c719950c2e29e8a62854b14fc29e8f75209109e627f86530d0e32143e24103801e13fc08182a51fc2147c328830b204e1c3424c8278861700542508f0d068e0b241b642a582060e8c18582c905490c2e08183f9001e3f84207830b0a7a1f1c386440f9fc2147c32b862d0ca213fc531853d20e21c343f5880b00a620aa1fcc4a1068e0b246bc86b6868f12b4251830b958a0ea454b4103801e148c328830b02060d1c1fc8fb90f7d0fe6164801509423c341b6c439011e13dc208840f0f510d1e185800f0a4619443188fe1095a0db429e834704f50db63fe90271fd50c2e08182c907660a9635b84f7155210e2081c00f0a46195c316810315ce2b1c57180531535040e00785230ca213fc5c2907102050a1e7b58a9e84f3158c3fc425d8a7a2bfa111c4a3095a2b120edc379169105361288efc802b0054683814c82f7249c1c940c589ee03141c9414d802a1d9400a8077029a0974377800f045605ec25c8fe103b63d1a0bdc3bb1dae0b2424b84390196030c27c84eb082205ec15280d5064905ee27b84f10e51053600a807702f60e8c1648d1d0f3e08ac0a681f38aa21554143414d829a10e20edcec909fe3ee40ed417b802a0b243cf86ef00ee003c11583bb1a3a1bdc0f98fb902f507ce25c814d0d51076e7868608802b005408c855d002a0e8c1fd41ad8456032466a803f01e104665f881ad155d00560f9811900ee146c11184b903b600545cf8243045603243ab8eeb01cd088e0f986ef00ee006c128822b0192046c0908eeb0e3108460808279167d07ce08c8211081a07cc0ed86a9174212e44f742118232146c1b684b9049e076c5cf8ba1039905ee7648f0d1762141c7e88371164505363a6822282330844128817b0231050e18587fe82330844128851b028604645cf85510519046603b814d042209440648119024200fc20690131cb608560c382a68423170c0f9420f8aba0fe20f9c077001e1bdc76486ef1e1a3ee413d418783e61d720a6c63704a205340bdc4b9038d05360a186370a3601dc0a6801b092605ec2a8818704a23bac75d417b8c6e09440a1828c829b09442ae850f1a6a05ec10782150422124c21a814d086e13dc2188392829b153416a842b029918de1b685c38972093c0e3455786de2b8a1b6c6ef1e1a01dc00786f71f720db221ac43509e2155a1b6cec91fc22ec20c3c18708690c3e24c87c6835b0ea457a4143845601da081c1030fe901de187836d00ee19dc7b88057001e13fc0a186090e1a194408b82810359005625c82510a8600521b6c077061e015c007836d003618dc0a1827b0746170c5fe80bd17a6275a2e1c9591a0e25420d6c9d70a45005673f80150fba0b0c16a81c704ee1d9a03bc07706da142c00784ff0a3e194438381ac88771ce4014838b087506b60d68c910c110dee2518790819f1ef41ea83cf123101de285830f001e0dec067836d0d4e1aac25c80771c9a147c32785c30f5a024400a87dd05921f3428590270fbd1aae1d1850b1e1a1f6c3558bd28fb7142c27f8d810ca2194c2dd90210f7a0e9c1d589088d4f0db428590270d4e0dc43ed87df9fd2363a353c30f06f6033c1b6800f0d4e12e4726850b0a3a193c2e180770f5a024400a8ca90fbb1aa406290068d4f142c28e86530fce13fc786801b0d4e1ef43ee8919079e363a3eec3d51b1d1f6e2518ae68f7b24c4642891a8f5b13c408086a9180609545c39043167e2d1c79988108f2312b4512476585921e7a1bdc00f0a160db44cc8cbd06f50db633b830e80af128c02b430f861e0b2400487650fae0c3c16487910f3e3dc4424836d1e1a045c6c747918a160db418782c90f220e8c3eb800f0a3e19442dd87ad0fb6142c28f86510b764084786841d20ca1c323d6c50b001e3ecc1bdc9bf1b9e22621b6c79107460c3c164879f0fae003c5d1851f0ca20db43d687bd0b760b24007837b0fb71aa427b901a8f230c3c16480090f221d9612784b90d5213dc3b2417782ee26fa3dec85b0f0a2e3443247658eca02723d6c37110951e4600787d70f22142c28e865106f616ec78687dd0fbe1074832827a8f3f121c4ca47919e1a13fc29186510b761eb43c887bd0fbe23b43cf8b8d11c91ef646687af149a26fa3d6c83310be1e1452688648f530eec41c47918b7613fc3c887df12761ea45c6891a8f23) (q (ReplayFast.packedGroup 6 0xf1a3d4c4a3095a2a5a371c6e317fd1e9e78c8e2100ea3302075c51f0ca613fc386826f01d51e7e3cf8d0a819b033437a479b903e1e6a3cfc79b19b6207c46f479b9182336c4a14791910a25123c5c5131ea91ac62a48fa30e1908b62ad822d0d6114ce28985328403103424285131dc608020ddc1d303751a9e0ea81ba89eb003c79e44e382b6100c2d98eb30c3a1d8c2718d3a8377054c0dd84f516e50e761cb839d1a61037618080dc88cb1a9c232477989560f1a232c87b03aa23fa0c6c98916b2286a0bec16b02d200a206ec0dd00bd04f66eb83991a1100d609e8035031a05f221ac1c908ca0ad212fc43504be25d40a988fe8eef154c2a88f4e8ebb1de41c943378e460cda2e6c5cd15f51d361d38f788dd712ac375473998163ada39bc4b71c31055e0ab88668e53140c603471981921b2c09047078192362a380c3b3191d1bce78b80148dcb0d147a946e39856313a0e1c1c303bd0e4637a83908d1f145434746d98cca385a36bc2cf1ad11afe66882028d5733c43bb4533890a14ca353c1d903ae20ea348c4110d0e1ada21cc411019209d2161c38d05861e8216ac4b902d60b545cf4411897210440b484388d0f13dc70086f48cff0edc5b586f505860e32322c0c9059e362a2b8cc8b0ae113ae28a84ea8c6f0f4c587461f8c3e104461a461f84321e8439b45f986fe00522fac509133d170e2578f2120a916e645e848f1b3d158e0ef8562861f2b6c365830e8ac7113424a8d9e8a1f11d43cc450796d21b1a27ccadb159d13ae2ac8e668933056c7bf4497937e056c4df816110790a362a88555051911e63658f2688bb140430f443782c209c62808270886b105c41b442b8e060d7a150c2a105150fe667c85f4861f0ecc76380c907f1083656d820c856300240bdc47102f509c632186bf0cfd05ee07e82b120021bbc07e82b100f203f412882710ca21884215830f0d2e0ab40bd442b819203f2138c5230a3e142c13842b18116053c158842b086a12ac5a78e72886b12c45b78e72885713642718f1285630ac41d1808b029e03f42558dd90a3e19443108935084d0ac6045814f1c8a0ac2207c0271cc90ac6045814f0562148a1f5c16f011509c650183a713e9096671884471ba105661dd8ca70e9503f6004847102b203f41f584a50a7a272c24b4159812203f4252853d0aba05642cc8259094a14f424b87d904e2142c7f383d30f9d09666ec825882b305641f5c0fd1bb2129429e825984b21c3207ec091061e12ec41680fd07d62c9c25583d7086903f68088a4701fa2c9c28f83d7086d03f636d80fd01ea2c62187c417137e3fec6dc8ce7107905660ac8f991e7905666dc88f0826b04d41eb8fe28123105c23880910072053c72240918122056404889530a1600e40a7851f056319443108c43137d056623c884a812300e40a784b1175633d42588039029e02440b34039802a056401c8ade855f1b643864159807200542fc80150072117406884ad15f61424830870c817f0b2c1ca4039807212ac1878998807300e41e883d9102d02461ec87c28073117404880d102b2117406884b1046a13fc6dc86e10862066c0b182af204e1c3433085090c52202c57f8aef017e00e20acc4b102b109c628f8f0f0802103a048c09108ba034421583d908360ac441682711e1d024622e80d1096225a40e2809087e7066c1568db104f50ac615682b11f7207ac3f583f30d4631aa215c4b119ce0344764842a812315040484497833610c45f7827a88bb022c004419b89fe066c26c84d71a6d10de60a8650886b2dbc813870c88632ff426b84df148510561678644830f10540c341a5879e0692185cb63170508a61dd845c808f011c114420f8a0616e2105c3db186d063e0c78690820b0e9c46a408b801e083c00a808b020a082c44f8bf515cd082e371820b06e222ea105c15b04161004739850906e22bd2105c371164d041656f906116423edc37181048117022c00a830b0415103e328864f055a1a92105c40f041e0054105442b8de61c32105c4ab19ce227c648879b11920f646098bfd04f60ab405e8c6b0415103e045801511860c2c00a8adf0dc641842358f5b1b1d0c3e673889e820b041457d430b88c20832107c999041e0dc44d9420f802a26e442b89990aba26fc72384791e1e360415886511312184c4d18b1307b634820d6c105134505666e780919c8e1c32045c0150122022c0ac859301a236e40d6420b87460e3c1c1839505ae01145e641ad99ce21020acc0150122022c2c980d110ae26640ac86ef13660f540b3c18f0dae1c32045c091002a164c4dc88c3128a054c04586ef1f6e245c1d181ac811700544a289b91186054c2c9846b01162c8465b8916811700540488ccd128a26e44618153011608ac658408b841e022a048c015192a0242067c47108fe20ea048c0150122005437780cf0b2605640b3820b1b7208561b88998841736e44d94167831e2c2437c88e0819f02444dc8a090f4e2512048c841118636e442b407781be0e52010c84111863e3442b40158a3601dc00a8021019e103435484b917f2023c1058c03042a094c0b382790abe050c0484279819231e210ac01500ee0084067808f081a380435484b9013a153c10a420b881a1aa42a18214819f00843b2800f1e1a033c185820b061e04641d18279019231dc2a98c72861f) (ReplayFast.packedGroup 6 0x30ec016805f0aee178c170850d074616845da8bb71772048c05a81271a8636f40598e930e2e08846e5829d088a00a409d8561014a029c273809680d300ec00685a1048500ee1f08dbf00a2370c1f3809109d230ea006c3e1000633740068dbf00760bd40288dc300ba370414b83e7068a02441ba8c3b0bfa0c842f385dd086a3722006c2f500a2370c02e8dc1052e000c66e85a1063a0c6c61d8dc9005a017c00685770bc60b8438b844280bb01446e18ba51b7e017418b8c3b01220f9c104405d86ce0bac1518003174a0e4a028c05107ca0bfa028cd5b06c60c0a022c5dd0bfa1d02002c00319ba043400240338cbe101a002c0451b6a00cc61d8191000a000c66e80b10146350c0508d0500a206cc6c94051987601440348bb905ea172418682991b8a0bbc749838703e901160198191018206bc02282f50b920a647a882ea808b00cc61d819100e6356a019c191000a01440018cdd006616845a98dc900ca0bd418e8d5b1b8a0fc426584d31b9636d42d58dc300ea0782002c5a11b0a00140d781b703c236d2002c00319ba00cc03885850bce03746e4819100ba011405880a31a8601a400285a100ca0bd418a8d5b1b820b8409484430e2e371a06ec05d032216845c3405d80ba0acc060cc3b0006337405880a11a0a028c6a1819100da364c17a85c905320bbc1758e930a2e3d447a48b9304a60482058c00319ba00cc0588dc501ba096c0608c3b0ad62f6a159c1af0b42078402e40c1832216842c781910162371406e825b000633740198dc105660d0c06085910b961cac6e3839707d20eb2159c00319ba00cc373425b85fa1a246e040dd800633740198dc306921b9a058c00319ba00cc2788c3b0162370c31f8ef4816313c461d819100063374019806d016237042b580dc832f04946824191800633740198dbf16f619ac61d85850b1a065c1828dc5032203020cbcdbf000604ac66e4191800633740508456825719ac2c2858d1dde00142c440b186222d2a02ecc3b1b0a36d44da805c80e7000c66e810d00e502467f98f3f0dc9013e75c83f68007000c15980c9071a02c40278d0502560b1a027c0c91e9a356c0918d428007000c15980c90b42024414d8a731b862e8465a8349009e096c61d40919b820acc6e282fd019202441f385a104b630ec0cb85fd0af617bc0c88bdb18ea0ec465a8d850a361b7c21782c50929065e1598dc505fa02441f383df06ea32d41a1819684b737041598dc505fa02441f3864115420eb418f82c50c0e37242f183af05c6370c3a1844280070acc6e28299000630ec18a80d51a0a0dac1a78aa08007000c65a854f009f0acc6e2830d17b615fc2ff809107ce0dd2001c2b31b8a03242d086df06aa0d0c6e1804f18760c341ef85fd0bf615ec2f88c7500be018c6c28003167a0ccc0cc82ed04b5013e02785a1062a01921efc0c90b421b7c1598dc501220f9c186838a81330d9c04c438b86860dd2039c073060704a46e3407380562f6c2bc858300e63bd41a185bc84130d9c1ef4191987615ec5ed8063196a0664104819081230acc181809101dd0dae1cc866d1b8d024604885a111190d3e2d08305061a36fc61d804f00c90c0e1598dc506060c3406a8c3a86070acc6e280911ab60fc455740918566371404883031b7e0d3c6e083250c820daa1a7c31918763fcc2bf85ff069e1b946e1833906863d4a1b5c2b3060636fc04882f51b8a0e2c6e0831918763fcc1b5857c87170c0c6df82f50566371433985e906d7182c1a783ac8607024417a82b31b8a1684162838905760c7c1898c3b1b82065c65a8fc50dbd065e5ed857f0bfe065c1cb8dc71ab61d041a485ad1b85065e5ed857d0c160c0c1d68dc307d216b46e340919b920acc6e280911b820c8c19582c901aa356c68283f107362bc423a88a281230acc0488537032e0daa048c0c90186032c6e4800d056602f42d08bb70122187c164876b0dbe0ce47dc832d071a1df40078f0d178e035435689970ace27aa048c0c91b920acc6e28197065a356c1f880911d521a141ac4091972a0ce45e38ad715a6034404841979b920acc1c482bb062a065c006874b17721eac67e434f87e2356a159c3bb05660d0c1a742b3871636fc3df80e1187600c47f985790bb61d4c1598dc105262d2c6e147bf8612038461d434f871636fc1a78dc101c22d2c61d8dc30ee30c240188ff3068a0a4c669434f871636fc2d082f70522032407086df187632d40188ff3069e334a38fc59d05621732181c30317662f6a0cbc1970996372a03ac1af00e916261a785888b43168417fc2ff1b8d02d609381251b7a02d468246418736035468245bd8e56370a2a7c34306920ce46e144f19ab613a6092845781b6341217fc1291ab50b1e07d8d42836706cc6d641d38a022fca0a1c1d302a6151c32881430cb5091e0688db8843305bc0ef8d9e82eb054c0e985470c7619040a1c5b10b7617540df8763040616f40f6871e8203173c83f407b8a2614c2012c4f104ae12e403d8219180610cc1638025167a1c0c40884d30b1500962a78025048e072a012c4f109d2162c080832f1d522f0c012836505fe115c5598b42820304040ba8f07167d01ee2788e0d0a9e095c25c807b039a3a9c1798b8b028501ee25c842f06be01ec12b84b9085e0d5c59e89871e121dc45ce47bd81061c623d6cc9d0562))) (q (q (ReplayFast.packedGroup 6 0x9e20a0c41104e904fe00087070e320edc32284a6827708ac712412389fe1ac2089c48504023b6425c8f9e82230094155410d8a0609bc0a98634820b3fb40bb40f1895630fa077c0ef096605840eb81bf0a0603c4101810d02263fc2078c5c10b7615242e78111193d03be0b084b30a0616cc2db83411d66174c10181fd193e137c087854881bb0b141d982d90c02127c80240d783aa054c6178762819f11bc6fc40c182b607640d180190b45025e04b88ee816b100430240b38a8609347af801a80f7121403d40b18956140432140a787b212d432140a5984e210c419816110c1028e61988c3128a054c4dc40a1911204dc12f40998f3e369a04bc157140d022610f814880eb0dc44f64073986a0b3c0da80c480e326fc035c00f1e1d01a600582cf096e0edc0658a730eb201761af80851eee0d5a028c509001e1d341978eb080970b742048448808b319c0c98dfa807f317463340378a061a72016c00f12150086255815b0e16137c6774007897e0764307400183be05bc01f804b008a00840038db900a2364411982050ac60bd46cf85b90956119c01684271b2a3c0c3138313063e14242d38d97185a213417181a10bd617b4773857f000100b66dc8051095600b42028e730842142431385a70b6e21340d08141080500b66c88233040a367c255803709b2142421086270b4e00b402e40379b2208cc1028d9f0956147c32b8037005a3a1c02ec1a3109901460eb81d5108d012e01f800709560114010816f03be012c02e80511b2216e46cf8233040a01a43508d9b09b210140728f03005a30b2034c4ab19ce041446c40518956014202ec16f008a008400384ab007e012c72288d103b2158c187879d11ae0f4c0b3405183b21b84468404b8dc220c201fcc33000d00de28f86510c4236446cf84271ce608cc2028205005a30b4072831901b2366c017cd9707363402016c43d0e223fcc6cb857708a63bfc0c08d82800f05bc0ef8465000e354c7b680450042014424a800708ca097c13985cf0ba2194c28f84d709b61424017802d11121e4413985cf0c120c3c51b402f8b7602f40ff899e805b30742c98fb50c11001e028849505ea123c21e804b08ca0084022816f03be00dc01f802f04660174616802d00be15dc2bc85e31dfe176c0928d01042e035c6c18cd90302001c15b8d9506263d146cb402d805a336406b8067824a340202ec05d02aa20ec0af885280bb0bd4017843d0746017407482170426019c0bf81271b6d019e0938c5280bb0bd401780d700ba019c21e817f00d611440928d1880bb0bd401780d710220174033c1251819017606b82f5087a017c0bf857700ba01a4033845300d704946814069824a1c44687405d85ea035c189805d00cf0494688405d8bc612f421e8c01024a344c035829b0d021e82017c811087a0e8c0b78d9101de03c4628802f00be05fc2bb80030bc6114c6f882e118021c441478df31bde01ac0658cfd071207d201fc16f040a142c119851f1b22196c12f85d5024e09b201bc051092a0bd4247843d08ca05bc0ef831f063201746c88def1be200f401b81c9052232e42f2865d007d01760288495063e012c1d1807680a3119401081df1bf208cc02881df004211946b140519bf2014462c80d900b901466fc816f1b3e017410282170e7a36ea025c465008a0084025805104bd01760928d1680a3148c32d85d504e6049c667404b88ca05bc0ef85630776366a010c0451eda11340688233019e077c2388465179611c4068847f10c212bc02585490b820082025c16f1b22012c0a3816f1b220c3c025c78307a622b2022c04500961dec41f404b83be1dbc0b7879f0ac636441198045175e3094025805100b9012e67b8f6d0a920bec02585d50b6e17043a4819f193e06fc10181f104aa043411f824d0a1e209a028c06708ea0144187879880a30f4c458404583be05bc3b7879f0ac616e46128f6d008a01a43b781df175e01c403980510df22152028cbaf0df201444bc407391be1c2c41f407192961dbc0ef8d910466081417a843d00e221fc4bc86fd00e6168c77f81a30aee3fcc5de860280e3232c1e08d9b07ce081417a843d00e20f4c1d8860d1dce26a4039c6fd09c6168c67981a080e301c418787c080e31bf42e78c9f024e4102034c76f02de1e7c0ef8563008a30947b68943118229fc02880678c6e0c3c4134051975e15247d785d5024e327a022c1df02de1dbc3cf856305ea2ebc6128f6d00ba152402580510baa169c2db85c1128626dc4608b1f193e068c0df820306e204dc022405d89f22052028c1df02de1dbc3cf8baf184a3db42a48e990df2012c2ea85a70b6e215446f89b1193e068c0df813716f5012e43f89790dba29fa022c02d16f100ee3b9873e801b082c10d83ec800b06a40fd40039ab604a40068dc51b8e01446e1800319ba168400283f1196a019c38b8dcb007630ec0168091061a017c6df85770afe133c02585a90bfe36d41c58089044e06bc6d68d85027e38aa01dc005196a00346e28dc700a2370c0018cdd0076370402e8dbf068a0114034405d8b42371c0028cb500ce1c5c6e584cb1b920c7c02e4069868a0e8202ec00500d100ee2d08067013100366e3805d001a00ec00285c900d31c0c65a403b832e371c01d8005196a012c033800d154201746e080511b860a5c0018cdd00d2) (ReplayFast.packedGroup 6 0x4c0928d67013e1c0c6608f1919ca19f42ec8b990b0a163406d8c7d1a3d036e06d8e2507e204a4714866f1696385418287a6824b386c0098d67013e1c0c0928e2505fa223c09580d5008104ae6b383f11bf23304672867d0bb22e642c3859703b204e2092cd6701b601060928d1e8027090c70a812b1c52004c70d813305220be416f8d66802701940208ce50486004c38185d904360baa095c70300ca010409585d919c904ae0328013043e04ac1758e1a843f0d9c0958e1a8267389406d81331a3d04ae1218e1500ca0104672870319820bdc095421b9c2a33041b083691c42186c149866b0b02175c6788332842f11d455a42138e6e0052106c5152099082e0418f9083ff13ec0f381ff017a2dd43628726841314f44b94201805a148a0fdc3b900d507d61de806a83c7105c28d8000835b12cc15880d11b7226cc0d683cf135506b64d5853f0359075625788da838b394c1a48cc2837f080c5fb41bd8e4e09120c9ce41061232020b3c6fb1cae095c7b0411985822c02078c66d06ce2d6c2448e8e8197078c4b240c7873e3b6c183406b846201aa037c371113d01ae037806b0ab614e45c58ec3051a09ac80b826680df3b0c67e406b8ab634f2034c4af006d00ce0ea806e805b01ac01983a3001e00b412e80690326053c0368223018d01b63ac864500b901a603484a31eb901a601983a3001e2bfc57d8c13055a01a2016c03300da409c016406d875201ac1d1806d156201c63d48759151d01b62468ceb0e66057c786406b80d60ac403883a701962c7429e850900da00cc56540cb8746064c0a7806b00e20e9c50184f513650176539800b059e12dc065805c80e301b403580330746003c07882a500e21f22078c06d00d60ac4019800f13e6195457c406d80da0eac1d38aa101e2128c0b389be81e33074111406d80d60ac41d1800f1366280c6048f3d017a053c0c987e3183a03c2035c0330746003c03580bd019204644df843102ce0e9c284806d1486053c0f381eb032600e451d8b1d14e607dc259893a82cf00cc05e800f086215141d184ab15f2088c4538759021a24aa08cc06b017a00cc007853d0232129438684311c8d046608c853d00d602f4019800f09461c3421885f4823314f403580bd00660e8c0078193029e01b425180c78246268a036c3a70a121afc4d9406b874600cc00781c500d601b40a78167050e06fc73d8c1280db01ac0e289b307460a94019800f024603c464782871efe06fa035c1c513660e8c03586f7054a00cc0078193037a053c0368123208e05ac0b4824b018e04620e2c3ab074e2a843ba83a707562a8460e82a50066003c0b3814f03e9059e60e806b07460a94019800f0072006c1ca8171055a0b2c1fc81c5030e0fcc157406b854a00cc007806b02ce0eac1d38aa1183a00e40a7877503eb07ec09181f51efe3ef20fdc9bf1efe267a0b3c06b054a00cc00789b3147601b401c814f02462d642e0865b0a3e1424111406d80660e8c0078c8f072a002c14382ad182606fa035c3a3072a0ab41528033001e06f4036806b0b26323c143890f18260eac0b3406b801e00b41f9806b133e22940a9892880db06f41d18395055a0a94019800f09fe3284129812100da0714324802d07e617dc57c8aeb0fca2b0a0e2c033001e07141d380f0838b07140facaf909622b120e2cc131f7906f61d18bc5072a0a94019800f0326341c167814f0f76048c36082530daa06f20b3c033084a059c57841bd870a0e0c0be819282cf30fc01640c789720b24085839080e3059c0c9406b824617d43864069872a02f421889a2806706f4034800f00d60f4401980c70e0e0ab456385091e1e01c4837889a818f00cc0de806900f3105c36587450192083408d8079017500ce0de80690066123432281f4806701a40de83a3038a1c1c38c86cb08f21d1406480c70dea00cc0c98169094d07160348d0700d60f4456f406b80d606f4034800f1fce1c1c1568f0f00e241bc457406b874606f4034806b0e0e1c6423c874507060e14588819302fa129a035c069037a12343228ab507522baa034c06901fa105c0de83a3001e146c27f81c50a120ea428f86510c9e18840fd882d00d6052462182ad03ce053c01c87f5071a0e1427984ed072a03741458c291d521c8c02383230d02123a0fdc3d316320f4c00785090a3e19443108c43029e00e41d1806b055a0e541d481fb01ba1a544c041fb8746142403582ad072a003c28f86510c420e341c184ff0c9e05240f3840103ee26ac83786a510d5071603483a3001e07ec20081c507b20f4c55f8fe714e601ac28f82ad0ca2193c1c6839509f6266c6dc86a5124a07dc51541c580d21ee4837878c80d306f40e28201100a201c1e88069095108061ec83d3157e01a457541c5837a0e8c1d48509040200e43f5846b029e2f4c05e878f038a117c6c0420180d228da0fdc80907a62bb20facab507522bea0f0c5470dc106f60de89ca837f3f3c55a41bd82322b6c7f441b79396409c0078a87037a3f6a0d9c5490c0a170477641a996b228ea0d1c9bf001e310a0d0c5010c8d065e1ff8d4702b611a434f4007894611bc00341138226171a0c9cc1f00290646310815b0de1060628a8eae82ff053c05e86c90029059e0a7812280971434025415f85921a420abc1b5067d05560da861e8293129429441478d96)) (q (ReplayFast.packedGroup 6 0x15045ac8526825f06a44d9403b8076211a080c14f06fd01fe37e810100fd047e1c98e91087504460f4850b09ea053c00a800f0d461b2206dc0d100c1029e29f8b6c810b1a6c12c407f82c2036a024c4af02a60bea01dc977129d0036007802d1afa33b400681c50b2a330a018c133098500a625581d4802f00a401d81af0dee146c01884b7010a02dc32885bb002e1034379814f040602f40058031806200a420686f3029e00ec0d786f7002e02dc06880490222006a024c4af00c21fac3c781a706de050a01dc0290a86103428b81f109fa01240b8803b0d0d0126014840d0de6053c00b80d10dee012403f81111e1a029a088c51b027d029e20e806080ff01240148017081a1bcc0a780d100fe006c7dc4049806200a42a1840d0a2e07c427e86f3096e0b3c37b851b00910216392813f0abd01262a1851706be01240b6818306da021409f801a80ff3c34030403b82d2061a012c025025d00a600b840d016e19442dd86f3029e00a401d8203017a002c05b86510b76053c5ac80d10f46029a01dc017016e19442dd840d0de6053c5ac8029007603440da81dd0e121bfc33c802d03dd00ee20686f302d200a40a78017016e19442dd868700fe14ec01280b70ca216ec5ac841b06f603440914029806200a412b840d0de6005c05b86510b76053c5ac803a81db1c0c2c5842f087101fe2068517054e038c27e403b828e00ea014c0ed036a005c05b86510b761034379814f01da0b3c76c8ba701c601fc0148d4903060b3c28b840d072613cc19b8eb081db00b40188017016e19442dd840d0de6053c5ac87a3122e051c51840e389f6079c35983928063005c20680b70ca216ec068811f1ffa12840188d070426053c5ac80a788360182018cffd0aaa0b2424381f10cb23a8c6838b4c802f038c08f82811e1a00b406889bf0a7a005c46983351a0e1e7200bc40d01c60a0424386f3023e00c401682c9016e034407680a70456005a053c9bf0a7a047c05b865309fe25b40538d070f6503b64df86570ae618e425e817713320d3461c40e3881a1bcc07180ed0fa612dc167842b0222077c4c4818f0ae104462068e0102d20edc20a40ed816e26cc32984ff207603b42578dcf06e626f432140e381c615740ae81110fa5057620686f3029e02dc32885b1137e1bdc42b88e1037225a2071c9b3207226cc20684b7059e10ac0ae8e0120be055c20a80e3204a0f847098c63061226220aec9b3016e194427f86f7020a306c2578609079e0dcc4c040ed93661eec076810591aa014446b40ed81a2095c0824021816e194427f86090a7e008205bc0d1040102be0d6891480c3048c26b84df1e2500ee5cd8a3a80630ce444583651db20cea00bc765081a121c1648af308661544299801701a2047c0188183030a018419c845502ba00ec0f9821d16c2039a030c487081a0c9a01dc76f038637bc6f28df31bf632e41a5849b15c900c6243840d0a2e2df200bc765081a121c00b8f81030a0ca200bcc870062121c28b888b002e0b9c08f833900c20c4418a803a80c3121c710811f081a10cc70a8551068a33c42998ae480771034243845917d63a2419682cd0d5600ec15e80b7015e03b2018c031081a121c7c082c9064d00c6243819d097a103408f82e905ce1154001802d05ea105c1028e2506220c5c2198e1518ca128419d80311c420a4c1a28523056a195c2ef85e10ae63b9c2bf806109a906762068213090e047c17a84170a2e1164445818505d20b9c632802d1c4a0c4470a833b006233c40ce8e20831f3cec48281d9108104e60ad888e8267038c2b440fd8dba056c16940f98d0e0b0c1c740eb891e07ec248403382a600ca06dc4b30df1035e7c5823880f7377407c40419166010458d807b154e0c2c58889ab004227f40f4815b08ea252458c40219356010458d807b154e035c58a80db16220ffc1dc88b300421cbc05e9075135e3fa206dc041163601ec1858aa681af01ec55380410ed22c6a020c9ab01b624dc02080d71622091c07e40d78082205c06d893700f62a9c00782c901ae02f463583bb183a2c2c4e58aef1fce17e45688f8f074e11b407540d78266003c10185c10cb6035a099c0db20a224da020c041162201ec6838aa681b7036c23f88b281b7036c588807b154e1d3c0af8b0b02660dc4568413380f62a9c3a782c908221a1c7b340db8d76063c45940d79fce147a03dc0db116601ec58d84830a46194431080d7162226ac0ad8c431631035e459807b1636120c06d85230ca216ec06b8133029e3e2c4d5413380f617e458d40d793fa01ec58d813301ae17e2099ca75116601ec58d848301b6148c32d81298baa049e39081271e5d035e0a788b300f62c6c24180db0a4619442dd89ab16b21bdc51a407b877a04a4459806b14ea076409c89fd0266156403d8b111356035c0ad864b06de28d42cc8ad0827339a4099c373161504ae1268f5e825322cc58a837316160f0c734806b13fa04a453a4125802a01fc26886f281b7036c58d83a915dd036e1d188b3024a2c4423d806b14ea036c4d5412591660e8c0358a75024a27f457783a51616156403d8b150253001c58c41259cd22c2c1d28aee81b70c3406040d79356081406d83bd03d209a420b893702c222cc0ef816f08e621dc06b830d1b35036e1588b1a808312ac2904013802603540208d668027) (ReplayFast.packedGroup 6 0x7c0118027028a05a423e8065012600248138bc301f63ac466f8fb91e1a09ac03080d90a0a1c3202ec75900b903b602680ed0172002c018c2cf003e3ac45a5803081db00b405c823a80af003c29186510b763dec0778f711092015c38640b9801e01340c0811b005a0634004851b02262dbc0b482d504a2053c0648cd51a6a3a445e8814102fa03b40fc80b9085a14642e2903b18622e6a08dc00904a2060402686770192006c08d8ba71da106360268181029e007c322820706e626cc79e8a028303013400a859f052a1b5a077c4db0a1607f44ae404d801205ec28d804d0302113450480a31e790136026817b003e03bc1d58a091052142c1eb8c9881df03bc0bd8b20809b03bc800808b02f6146c207824f003e335402683e10b9a1c0c226849505ae064a077c0ef001e15740c0817b003e2824285851f0ca216ec1b78adf0b3233ec10540ef8aba093c0c0817b001e28240f4850b1e7a290c0a780bd01de00e20c0c17b137105d62b4801e818311d4060412d82b604b20b9c4b30d0505ae1b7801e82870f6400781428273092c376401982b60062095c37f0071044e0b5816909721b6c6c3867e81df39bc79a40dd891e0a82057c0dd0e0101fe182801e80e312fc59940338cea2caa00fc071156e04ac019801f0226007c4c4812b111e02bc2ac8033050a2ad44ef83b500d6295c6078c6900fe2f043fa80ef122904ae09580af09d6007a095c01f015e1564095852f07f504ae00f8181015f262403880af003e04ac0fa8a52815f02bc00f81390a9615d209cc0af003e04e434c8172827304e40b9c12b14ad04e6557801f111e118c09c8ab5015e00cc142855b045a39f436e83d70fa22dfc3f94139803e04e4057412b80e22adc057801f025604e624283bd041904ae095888f155e0a1455a812d80321b742e783ee825700cc00f814f0b8e04e2057c01f03ea02bc52b40b381661c82057c98913be07a4557828502561fd409680af1f36054e1e78040815f2abc4c4812b0fea04b4057813982722ad2057c9df03d22abc0578033003e0a142e38485081a053c7cd83d5186a2a6a096c4ab095a2a3c55a8257153504ae09584a3157504ae28182851f9a173c374888e815f2adc038c9891576128c05789df00e20a145f4862d0896223a057cabb015e01c421e8033003e0a144c48503111e2acc23784a30412152431d85c109aa07440ec8a57049e08b40e3814f031902ce0d085ce815f02bc48a81d704d201c421e828509822acc447846f0b86077c5ec40af94ae07d400f4071815e007c0358041003e0f3c03840af815e01041e883d3079e2a6c3fa87bd155d02be52b80af14362624447846f122a00cc00f80b315761fac0b9834302e902be48a8989111e06ec55d407f8a8604aa019c9890066295c2aa854d00fe2ad42a886ed122a06b4057807f156a12dc54d85031f163acc094cc9b008102be2aa854d00fe2ad42a886ed122a12dc54d8abb0a060a144ef888f015e07c40da84e500820f4411b812d033d01fe09489150066295c00f828502a601fc3aa8aae836b155474284c882a711d4447412989760a1454d888f0dba047e1e8804080672aec01981b5156900ce019801f079a118c0a9888e806704a444781b908de286408f80330972085a08fc4b7042d00ce488811f13b6261481085bf0682007c0358a9500661fc41da801a837304a400f846304621ae2094c129036b12dc00f806b15360dc40384129911e047c55a89890572277a08fc88f023e12e455a84bb025206d454b8371155506d600f869908c608b450d815396fe2622094c755003d047e447801f045a02be55d898914361a9c48a4071876a2aba00fcabd09fe0a1400780af039e007c30487150ca202dc506401f957a007c057811f156a0edc038411f850a040615880b703421942057c989157a02bc0e18ab4815f02bc55e8989001e04040048a57016e196c094888e820305fc4ef80b7111e19442dd8101029e054c00a82571229040637b818c815f1fd41e98040803f02bc55a81c5036a007c3da825712f9007e0578ab5036a071455e800f0202095c16a8015003e2a84016814f02d2142461890030d0e284c05e811e82032af400780af156a07143f7800b017a00b40809002836b02bc55a81c5157a075405b86510ca616ec0ee81b50fde06e400580bd035a080a0dac54709fe006c0f981b5059e07bc06280a71e2e308451d41f3802a308450941ef836a0b3c0628f17029e2d6450a41dd838a26f44d941d5815e2ad455e800f13be26240bfcf3d02fe30220e2cabd03aa003c27f8285151e18240e241d5815e2ad455e84ff050a073c0ea89dd016e19442dd86090f52055c05e8101037d07564df800f050a1c5479e8c091a7e1ea20e7c00f09fe0a142518209038b1c34328850b016e277a057cabd050a0ac405b86510342071455e80af056202dc3288621001e2abc55d83d7039e1fd20e2cabd056202dc328841709fe0a145498346838741bc44741b98e5a24320d6c153111d01ce2498072813b05a404e41a98aae2ada09fc6090a8a14f406d89be81af19442dd865309fe04fc64d80d6834f2fdc5ac837a813305bc04c419d8a7e16ba0bbc4ff1e6e02da0aec1c10115051e00b8492828712b4030413f9f162d644e14085872e311a01bc9f5006e268a02cc6e315fa021402c41338b76)))) (q (q (q (ReplayFast.packedGroup 6 0x11f401e4025801200e403e80250226022a03ec0191185014e06e804c8097053c025811102861e12025c84b0222216a01cc019136600e445a403d829e3cf443440398222217a00cc4ff00320ac405b86530da2010200cc01902f602dc328862108e20344045814f18862b9a00cc2b100320344573401d817a007200cc0d1133211c405b86510c421a5c15684010032034451480b70ca2193c068894d0d49006607080d1001202dc00c84710ca21884621814f0d2e0ab401c86570c5a193c020803d080214f423880d109fe2b1c4cc8fd115c60de40a8856d00a612fc0f6804b1d5900e601c800902e207c42a1851700fa1d7427e407d830e00e40b8824b019a1bd403e81208033034400480b70ca226fc00c889a81a30ac406880b70ca2039406a82ad032203b420b875b0335035607080d509760ac41af808301d503b615880d501c2092c07280d10a8e1b840a782f301da039415880d10a8e1b840a780e101aa02dc32d85d50ca218840e8868d01d60ab415f82d1083e2e5c1fe81f102e2150c37b824518e209545a6826d0ee62a0a075c1f101d5025e38e82bf012d03b615880b70ca2151c07080e501a21b840a786210d2e0ab434680d503e20384075c24b070209145a6839281ab0354764810081ab039415880b70ca216ec0758b5902b6038401480410c9e0f4c07680d5056202dc32880e50b760384014880a81db01041e984010f2d03ae07280ed02b6038415880d1016e19440758ec901ea21b425280ee81eb01041e9878681df05dc15840ed85620344072802d1d92078478e40eb8976094c041835f055a07340a78fc681cf12ec15683551f0a108a047cf29011d039615880b70ca218840d1814f137e038434684ff094a1f0c0ce804081c3078c0bd80b70ca2188406880e11866310a070c1e302f608ac24b81e302f6105c28d80d102de369c24a80dd801a0faa06ac50903b501e61db87070e3201e425340cb84a2153406a81c70eae094406a85a5010613cc37780cb1f8a1c0a065cba91e4a032c0738b41046205742ce40d584a203542a182510a960a240a6826681ab0704798811c8197415c10840b98a061982057c0410b9a291204bc2d1087501ce1258b7080a312e412581690dee2dc2027c4c3064a007a023c14702a900a66928b58802701cc006c48d00520b148198029077201ac361838309f60ddc83a830b001a0b140238d410aca013c0fb8012809f025c020853f017a03fc02786190b9a16d428181d307fe1bac64b815b10d1013e04b83e100820144057818b009d02be13083e1015e21c470540af84c2382c6d2815b078d025e020853f08160f3c7f6867b026a083c0ca4051829e098429f80511c161de439440519a1a013e1308e0b1a9a000c3f4887101ea032a023c02920ea0ee416280df065a00a483a80df077201ac05e830b001a0b14231848913961b1c1f080410a7e128425d816f008618644df80a31efe2d7c6ac40438e52159c0524029809e2b6c0238041001a0b141dd8c1d071a02f41bb8029094212dc25d8043102a3db429f86630cc2152432186171e2a170402880b9015e080c04b81610832231c49640af84e210dc05780970a2224b205cc9b30f82259c5ab89a0815f190c30e866104e210dc04b894703d20522028cb31136e209c51f823d1285010e020853f01c100a660e80bd009e011c0068043005201444c589f1001e290a028c029001a013c02182b1058a30741ab832f008e0eec1c68377017a01041e780510e3e0f2430a8eb31e5501460218041079e00a460e80af017a14fc006800f02fe0144473810d10b900a6021804f13662b6c7f684ff058a02bc1ab832f07760e341bb80410c320df401484af0209010e4e0804315b6013c40a82c5183a02bc1ab832f07760e341bb80bd00821e6c05c8e9f079102e6027859c80872b6c02140af858a0d740ac841107760e341bb8c1d017a013c56d8047008214fc00680af05622dbc016800f0cf628245d8875117ed02be7b680410a7e046440a8b3b0df62cd42008e7500cb27040f58a48809f2b6c16283b30e0201940278411015d013e162804707662b6c1f3800d05ea1184057826101ba08cc21e87ad1c0a382400483b10c0e178c0e4804f1c0d011e56d82c501720ecc38080af0d6e30a43678385008d02e6020853f001a02e425084b701aa0386158802d001e19ec13d40d5902a003405c84b70942010429f82c507760e347b683770c862cd44e08b011676283c20088c68173010429f82c506ba02e440a859d00860eec60e8159071a1b3c1bb8357065e0f2430b8c251eda198a05cc00d16de0ac427f82c506ba010429f802d001e147432980430cf630740ac86cf1ff6190a021c3bb00b900361dd82c51d8e0174006816f183a010c0c3806594e6030c3d0804709b9010e00683bb058a3b1c02e80130aa215d400088bd091e08ac04c802d0275004e1dd82c51d8e141c1af400d87760b14763805d071a307425d800d0d8e037c06a8225183a0b141dd82a114e60e3427d81f701d6098a006c2c5077612ec1ae8cab071a13ec27b84f309da060c19b8356801703bc3eb818101da2d1402180b9009a002400782690e0605b4032824f0d9a024c750801301be03940058391067a10bc006401380861bd4009842f01f203841c940ef8fae06040768185168a010c05c814f009a) (ReplayFast.packedGroup 6 0x124019802907aa26cc51d86a700a501c602b8073001a12ec0b7807080e7035c02a8013000a034436e402981de00a2038c22b01b5015e04c8115018a08ac06a8073008204641f080610776388c6b283f100ae01c451d40bf87760e0c37a87a1017d045604c80dd1ffa035204cc00d01320b3c645842b045605d204cc00d092a113408a822b01310456009800d200203ac22680050032126402a40dd81ba1bbc08a800d02510456249815501a90426063842f009d03861c1838c81bb037400283ff0026015469d811b0956189c2e08b59008e1bdc0704049802a0154024804681630cc424e402180421bbc02840218026014437b8503004203ac01c80170162042400284b917f20442084c02101d602dc36e805481630064104862b02420372028c051004201b605b80050162187400c8401002634ec02a40518026006425180b7004200b4026807d097203ac28181090a9207c40288687022a01b401c41098042004c28180eb005a005c0f4803d003202dc324864302563ec42fb80bd029e055c0258041026a0de419883fd046e1aa408482ad06a502c607580b08257159c00b40b5803202dc05a40f5804603ec75540f39712360c22d89a481c7077c23280e31b05036e06d844d092a369a039c0f5136501c608d82fa806701cc01480710d4e00ca076c3d10095039e0eb85d508ed01e603c809681c3005c0cb805480f300140108078812f006c010c01902561bbc0268133008200f41bc809700420014200825501e614041268237009612ec041842901da0d6c0e8835f1f4e039a04bc041025e04ac3778133008203cc5b38021000a093411f8ddd03ce07c40708097003214fc28084010c461854735804a826b14fc070812f0c4504ce095874509f60912095d0010251008600c853d0082095c010804b07a2004c28186630c2e04ac0798e6b025f0de401e412b8042010412b80190256012c1e8853d0026140c2a485d5009a01547978255190a3acc5dd86bd1fae005a095c6ef04ae04a6025812586e200e2091c25303963b146ee41218896015208ec5010365046e002815b0025046601c83dd007901861e783d100c1017e17a805e80c70bd4031407585ea01d200fc2fd003d045e180801e82270c2400f411186e6007a086c30d003d041616d801e82030e9400f40ff8902007a044c089031503e62b8801e81eb0dc403840ef87aa015a076c00d003e081c67440eb80820f4c01640e588e6007a042c08501d6039469540eb887e0e72042c0851a560e6472540e5827a0e642208e4881c71f2c3c981791045031e063801e813b12943468039029e054c17d406d849612e41db806d01f2328c04e4005800a2cd2032c00500c90266002809881c3001408c40dd800a2ce206dc0050f3d035e0028ace81ab001433840d1800a30f2066c0050edd032e0028164818b00140d540b7800a3e22057c0051ec1022e00286fa80fb00143bf4075800a0ec2039c005124101c6002899680c3001456b4057800a22e202ac0051195014e002893c809b0014545404b800a2ba2023c005149100f60028b00807300145944033800a289a016c005105d00a6002889c804b001472b4021800a059a00cc0051675005e0028a0e802b00144a54013800a2702007c0710065002e0ec89d280131c0c5a281ca800b006400280170082001400c8009024a053c010800b0a36004c05b86510b7604bc32984ff034e029a004c00b204e00844e58005016e19442dd8019001e04ac016827b029e0022005c0290009002601c8747037d001600480210032003c012851b00160b240068015029e012c01e8047005a146433486510b76015c06580e3000a1044062868709f900f600c800b001a0054025814f0042003c012803d003600b429180d7008d00f602581170032002c0068015029e00847dc8f0d0079012e00c800b0042003c1408487005a012c0db83e107763952025c0191a0e002a023c9b3137e0dc44c9873500e900f6007870d00c2373a014c6f70013146c01080090032157c0148047009600f425c8015029e02dc32884ff026604fc5e087a4809712e428d855f001202dc32885bb0ca613fc12b8041002a053c39280a7025d011e02384a31511011e01084a3164e002405b865b0baa009439080190052011c09b8b50808f12b4251825715cd00e600a814f034d00a60108009003200940c7803d0552002405b865109fe00540a7813f002a053c154800916123e9402380288043008401c4047816e19442d8835101b500a600a814f002e00a201cc7d70032010400a814f004a02dc3288631002e00a401c89bf209626ea01cc041095a409c1e8800f024500a605b86510b762b9c4cc8ae316b2015451481d90dee2992010c019001a00f40054019804200b400c8afb0a121c4c59940218052009400c8b330dde00840268a091ad61944309800d003200e456f402180321bbc5908041079e2ccc2518020807302bc57d40298a36000401c8009016e19442dd8019137200a45208ca1097602f4101814f00e500e600480b70ca6006427f812915bd009601c801f06e6009201cc8c9001e009427f800d005a148c328889f07aa0822012c02500fa00e401ec00d0a36011a01cc025016e194c27f80411936227a012c009004a00e445d867700a500e6012800910ae014c01c800d0096022a01cc01f0302)) (q (ReplayFast.packedGroup 6 0x1ac1b8800d015d00fe4ae8a09018201ba01ac4c1007a338c4da81990006011401a84cf18a2022c03e8313081e37bc141836706c237dc6f983e9012100d60018045007e111c6444033831635ec05a827d00e1003e04180c28013002458b800f0186020c059807101ee00cc5a2870301f900ce08786d900fd002600780c30106113c70b80090132027c0874009801e030c2288003016601c42a985510106118c079843d1bea0024671803c80132f8c5f08703001232fc01a8da2801f003c7118ea116ba026458b400f8b6a130408b8e170da6389c0898e25020a003c2a88071016a062a007c033007a389c5f2811900e213b427780b5011234347048c71001e368c0ad8084820b01f4082810a8233154c0198d7b00a9045e0898e25023202d403885510aa6045c178828300fa103c02a80328233389c0898e250316045408bc0f7162d0456178828300fa0c642078ab90be5044e2318073016a044c2608e27087e110470b800303120a0a089c0f71bea13342608e26821b012402c407f822601fc0868c5a822738440898c60821f007c08b8c60821712fc57f4059813a0162045c10d18a102165ef808a80b3016407180eb010a3312083c10713d902a600380a881c30d9c00cc2830c9a0382005c0190015042600c8878802f006400b408f8032023a083c019154503c600c8f2c800303c400040ff8032063a050c019014103f600c877681f3006410c40f780323d2207ac01910e103ce3c5800081df1a3c00040ed8032042a075c01904fd039e5c4800081cb00641e340e380320f2a06ec0190789036e00c8b7681af006412f40d580321d7a068d0690001033600c8240819700647e140c796aa0002062cea50001030e7448000817f14c400040bb8a56000205cc559000102de2928000816b145400040b38a260002058c3b9000102be00c8a64815300643d9409d8032098204cc01903c9025e00c8264811700644bd408389120002040c01903bd01f6245800080f314bc00040738a6e0002038c535000101be00c89d280db0064542406b803229ea034c52d00010196117800080c32e1c049866480bb0c2c0004057803229aa02ac01916e10026004816e80a70fd40004051808e0136002804b82220092024c72718e1011e1de8000807b00a445d806f005222ec01dc00d022100e600c816f0146063c0ef8bae806700640b780a3031e077c6cd40259366009482480330d6a2c84072803900762b6401e811f0df100f60198b210d1626ca01dc2ad057e0b4401d814f02c21a3449f403b803229ec3b0842709c23f1c3138a3b0b9e170412681ff0e76166c073893f0106048a01cc00120660092019c0250d2600c68198000804b00640008a7b13660ef4012803300721214018870f06fe0b3c25b842b021100e60aa870e8067006453d89b310422c8445d85d30b7e03f4390815b021e080a018cedb179d00960188025117500c600083bd02d6017456c402581fe189435a8b210182056c01240078002001c01883bd022200144d94031800200341df8215136500b605f874a800f000401689b90616001c08889b2800f000400c89bb000e25ea016c001003226ec4bd802d026e26cc003ce6912ba215c00389be805b00644bd80410a7e0f4c059885680531d5400040258226109a010c1eb03d2273200cc1f50001005e1e3846910e100560b78019002a005a00cc339009d0056000806b02de077c231853f002a00646cc8c2d0ee2365200cc00102de164c29f806b08ca006437c89b28033000403581370df200ec4b687951b110056000816f03be005200bcd5518461dc46ab401581c603cc3c087890dba1eca009c0010a62144c0634005935e000600a8039000200840758005002e0144016804700260edc3ac804b095a005c002805101a2140c01283770082331c00c4021802a00140008257009601f401c8001000a057c0b54015802a003401440158002001425c837100960b3c0ab842b006100160198041015e001400a84630096000409281b102d50056002801501da008400985030a7e032c31e40218026001401e800100420f6c08c804b02d635747fe40218a7e02e43088019148a012a002c0170002003425b82cf019a077c21580f8800301b4020807900420004024803900ca004c02380d1000a012c25883d11a963adc31780bd18d60ab400c84010162304a024c07901a2001428080470002012c25883d50cc218441f3803d0082046407b8106804300040b5804a800301b4009800100f20344002804700ca00e400c809d00420052000c079000203243a280bb0d7900ce00b804c804b07ac39c402182a605ca000c001002f1bbc010800d0082005c012801900c2046406880130a061984025861106623fe401e4021822200e200bc09701d6005c09480330042053c758828b000a022c15680b48067037404b8017025202dc00c8013035e03ac11a832f00660a3c1c18b75008202f408c80490b3e053c251872880930064281800501160124330837d02c618a40544033865e005c09484bb207e02dc00982490a8600cc5e180410232014c3b3827705e5014e04b80eb029e03d474d86f50092030c5eb40498032140c002808b0802190c7f2837c806712ec168808080530dc40254017812e03ac0148013002a005c02a80b700d100a637b805700e212e400984b70032) (ReplayFast.packedGroup 5 0xac007832c8007037c001402b8176000a00ec0b70005005603c8002801f01a4001400780ca000a002c3cf07a22b62000c029001e000c0028007008e019402e800d0106006c00083130082062c0708031072a014c6c68889034a005200dc003008e0c7c03b40018006001c01481090102011c02e816f1112366c03a860b0afa365c616800d000a02ec032804f0576306402f8397005600046578fc50119001602380050006006c02e816f000e22240408109003a00bc61680471b3601d4305857d01f201942658da1053e052c031402f8006011c18a8076803b000c00d8047000e042402e8889010205bc19580d900ce354a00dc029001f0094003c03b000e017408840078036003c04085930072000c1f3804700ca001c281802f017a01041ca83cf014e0ab43048eb30b9e007405287830142035c098810304e5007608e8c4c800f000c0b780650152001c3d7879d0faa3ecc3d88783175a1aba00dc00f0076044402e8593003602f4019802f06e20072019c11100ba00e2017c00307ce019402180cb1f7e04b4540401d800e1eda00dc111001e000c023838f070a13ec276839500ca02ac07d80e9063e02fc2a980cc801f0f9c00d800307ce003c02383e100ca037404e8adc801f000c257804700820f3c29f83e700ca02041f0800f03ae00f401b83cf0a7e0f747018bd507e24072007c3e7008e01041f0808100ae0f7407f80571c06040402e816f01ae3672000cd9d01ce1c14000802e8007011c001400b84960332004c5530aa23b8c02a400380a2002c00780d5010203dc078800300e6031427680b5012e062c1f18019005a328c05580270219000e004800b00a203dc007803d00fa000c1f1801d137601b45978b23025a0fa45f3401d80a2000c01e8033003a26cc00682148067000c028807d00d500760ad8cd70c4e175409380448007014403e8463001e00f405c80ef00e2062c2768003006a05e44ae8a0902b600743984009801200cc23180c480670144712807d001e00f400480ef006600d65978a0b166e0ae44dd403380160144007800901de062c06a8e2701ee0454369401f8172012a005c00b0186020c026400b807a002c0368033006a07646fa801f1be22fb4045870300c20d640d440358066002c4dd806d007a01f459781d9179604b40028b228067002c03689bb007a0314591804d03b22f2c096805d165d002e0058033031635ec05a807301fe3644051807d0099002e01e800302f200d403980b50016033a01ac03d000605e401a805b009a01f401f80ef00120c6402281d91be2111c6fd806f16ba26cc1f48df680df00f4060806b96420dc40068ade808b))) (q (q (ReplayFast.packedGroup 3 0x2b72002c00500522bd2002c029136600a451d8541131601041bc8009004a280c02e80c7001a18cc5908b2315b2001433340098002007c00c802b001e002406d832a8013007400f85510aa603b40168011000e002400c800d005602e400781cb0136021c3ab80d107c20cac74984fb0452130438d8058803b007c2a8855301da00b40138011001a001c0078093012e03dc02481cb098e1d5c0434019803e0034003855300561544007801d00320254049809701ee0b946208001005a00bc01181cb009200c45d08ed10ead00762a98551003a03b4000401d8002007c17480070056007400784130012131422c4031803e) (ReplayFast.packedGroup 2 0x2007c007001213b4006c047017d001e003801b00a1001e00a800d000e00140288001011e00b40088023004e06f406980fb019203a2006c0050a86002409c8000800b001c002856f008214fc028800d0012031c02e8005013a003c07580e501c6041c1bc850d0962021400b80f502b6008422e400f8162)) (q (ReplayFast.packedGroup 1 0xe3a000c001000e002402380128003003c0038005001202c405f838d19460e3c05a82bb0eda025404b807b015a001c0588009017e02d427780050016) (ReplayFast.packedGroup 0 0x9000e0004059800c8003003c00080470006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25653 : (runProg 6 (evenMask 217) (s25653,get4 s25653 0) p25653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h15 h28 h30 h40 h56 h63 h64 h76 h80 h84 h85 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s25653 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5008 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1312 u28 28),(R Z5490 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6733 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3703,Z7714,Z3703,Z3703⟩⟩,⟨⟨Z292,(R (R (R Z5126 u63 63) u84 84) u127 127),Z292,Z292⟩,⟨Z1650,(R (R Z5642 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u56 Z2685 56),Z6881,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4104⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5243 u117 117),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u40 Z1825 40),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7204,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4388 u107 107)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5355 u90 90) u109 109),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z2105 u42 42),Z6232,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3372,(R Z7489 u85 85),Z3372,Z3372⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5041 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1386,Z5535,Z1386,Z1386⟩,⟨Z2582,Z6778,Z2582,Z2582⟩,⟨Z3776,(R Z7757 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,Z6923,Z2772,Z2772⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5266,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1864,(R (R Z5842 u63 63) u127 127),Z1864,Z1864⟩,⟨(R (R Z3094 u28 28) u64 64),Z7258,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4494⟩,⟨⟨(R Z992 u28 28),(R (R Z5388 u90 90) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2212,(R Z6316 u80 80),Z2212,Z2212⟩,⟨Z3505,Z7521,Z3505,Z3505⟩,Z4925⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1496,(R (R Z5576 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2620,Z6812,Z2620,Z2620⟩,⟨Z3832,Z7815,Z3832,Z3832⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5181 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1744,(R Z5718 u107 107),Z1744,Z1744⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6999 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4232⟩,⟨⟨(R u1 Z823 1),(R Z5299 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5964,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7321,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨Z1114,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨(R u76 Z2286 76),(R Z6452 u85 85),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3570,(R Z7590 u28 28),Z3570,Z3570⟩,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5096 u84 84),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5604 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2665,(R Z6844 u28 28),Z2665,Z2665⟩,Z3873⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5743 u117 117),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z2945 57),Z7124,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨Z882,(R (R Z5332 u90 90) u109 109),Z882,Z882⟩,⟨(R u71 Z2016 71),(R Z6044 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,(R Z7437 u80 80),Z3317,Z3317⟩,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5455 u107 107),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R Z6553 u28 28),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127)⟩,⟨Z3641,Z7630,Z3641,Z3641⟩,(R Z4983 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5025 u107 107) u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1360,(R (R Z5498 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u57 Z2521 57),Z6748,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3727,(R Z7737 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z296,(R Z5132 u84 84),Z296,Z296⟩,⟨(R Z1656 u80 80),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2700,(R Z6889 u85 85),Z2700,Z2700⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z657,(R Z5249 u107 107),Z657,Z657⟩,⟨(R u40 Z1831 40),(R Z5821 u109 109),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z3021 57),Z7220,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4408 u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2171 106),(R Z6245 u85 85),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3380,Z7493,Z3380,Z3380⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5046 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1393,(R (R Z5541 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2590,Z6793,Z2590,Z2590⟩,⟨Z3784,(R Z7766 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z5687,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2781 62),(R Z6940 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5279 u107 107),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1868,(R (R Z5852 u63 63) u127 127),Z1868,Z1868⟩,⟨Z3114,Z7274,Z3114,Z3114⟩,Z4508⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5395 u90 90) u109 109),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2250,(R Z6348 u80 80),Z2250,Z2250⟩,⟨Z3517,Z7548,Z3517,Z3517⟩,Z4930⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5076 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1530 126),(R (R Z5586 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2634,(R (R Z6819 u28 28) u85 85),Z2634,Z2634⟩,⟨Z3839,Z7828,Z3839,Z3839⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u106 Z1752 106),(R Z5725 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7042,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1928 40),Z5977,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7332 u85 85),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4642 u109 109)⟩,⟨⟨(R Z1125 u85 85),Z5425,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2316,(R Z6484 u85 85),Z2316,Z2316⟩,⟨Z3591,(R Z7595 u28 28),Z3591,Z3591⟩,Z4959⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1606,(R Z5619 u107 107),Z1606,Z1606⟩,⟨Z2670,Z6849,Z2670,Z2670⟩,Z3877⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5215,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1797,(R (R Z5752 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u121 Z2954 121),Z7154,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4322⟩,⟨⟨Z897,(R (R (R Z5339 u63 63) u90 90) u127 127),Z897,Z897⟩,⟨(R u71 Z2022 71),(R Z6112 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z7457 u80 80),Z3323,Z3323⟩,Z4688⟩,⟨⟨(R u57 Z1239 57),(R Z5460 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u40 Z2459 40),(R Z6560 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3647,(R (R Z7650 u28 28) u85 85),Z3647,Z3647⟩,(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5031 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1372,(R Z5517 u117 117),Z1372,Z1372⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z7744 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5139 u84 84) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1663 1),Z5656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6901,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4130 u84 84)⟩,⟨⟨Z667,Z5253,Z667,Z667⟩,⟨Z1846,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1846,Z1846⟩,⟨(R u57 Z3034 57),Z7241,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4434 u107 107)⟩,⟨⟨Z974,(R Z5367 u90 90),Z974,Z974⟩,⟨(R (R u106 Z2186 106) u122 122),Z6260,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3420,(R Z7512 u28 28),Z3420,Z3420⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5057 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z1439 76),(R Z5559 u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2605,Z6797,Z2605,Z2605⟩,⟨Z3803,Z7780,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5170 u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1724,(R Z5694 u117 117),Z1724,Z1724⟩,⟨(R u62 Z2789 62),(R Z6949 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5285 u109 109),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1879,(R Z5858 u117 117),Z1879,Z1879⟩,⟨(R Z3118 u122 122),Z7288,(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4536⟩,⟨⟨Z1077,(R Z5401 u90 90),Z1077,Z1077⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6404 u85 85),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3528,(R Z7576 u85 85),Z3528,Z3528⟩,(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5081 u84 84) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1542 126),Z5592,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2646,(R Z6829 u28 28),Z2646,Z2646⟩,⟨Z3859,Z7837,Z3859,Z3859⟩⟩,⟨⟨(R u76 Z522 76),(R Z5195 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u106 Z1756 106),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7059,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,(R Z4266 u90 90)⟩,⟨⟨Z873,(R Z5315 u90 90),Z873,Z873⟩,⟨(R u40 Z1939 40),Z6001,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u126 Z3201 126),Z7392,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4650⟩,⟨⟨Z1182,Z5437,Z1182,Z1182⟩,⟨(R u62 Z2356 62),Z6508,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3616,Z7603,Z3616,Z3616⟩,Z4967⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5628 u109 109) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2677 56),Z6863,(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5221 u63 63) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1816 u107 107),(R Z5796 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2958 121),Z7174,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4346⟩,⟨⟨(R Z913 u84 84),(R (R Z5344 u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6184,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3333,(R Z7467 u80 80),Z3333,Z3333⟩,Z4704⟩,⟨⟨(R u121 Z1274 121),(R Z5474 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u40 Z2472 40),Z6592,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3663,(R Z7690 u28 28),Z3663,Z3663⟩,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5036,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1379,Z5527,Z1379,Z1379⟩,⟨Z2564,Z6766,Z2564,Z2564⟩,⟨Z3756,(R Z7751 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5143 u84 84),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u65 Z1689 65),Z5661,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2732,Z6918,Z2732,Z2732⟩,(R Z4146 u84 84)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5260 u109 109),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1854,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1854,Z1854⟩,⟨(R (R Z3069 u107 107) u127 127),Z7247,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z982,(R (R (R Z5372 u63 63) u90 90) u127 127),Z982,Z982⟩,⟨Z2196,Z6292,Z2196,Z2196⟩,⟨Z3489,Z7516,Z3489,Z3489⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5066 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1469 u30 30),(R Z5568 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2611 u122 122),Z6807,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3826,Z7799,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z430 65),(R Z5176 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1739,(R Z5703 u117 117),Z1739,Z1739⟩,⟨(R u126 Z2816 126),(R Z6982 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4208⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5292,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R Z1919 u109 109),(R (R Z5868 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z3123 u122 122),(R Z7298 u80 80),(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4598 u107 107)⟩,⟨⟨Z1089,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1089,Z1089⟩,⟨(R u106 Z2282 106),(R Z6412 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3563,Z7581,Z3563,Z3563⟩,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5090 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u15 Z1556 15),(R Z5599 u107 107),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2661,Z6837,Z2661,Z2661⟩,Z3863⟩,⟨⟨(R u76 Z580 76),(R Z5201 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1765,(R (R Z5737 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z7084,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4294 u90 90)⟩,⟨⟨Z878,(R Z5320 u90 90),Z878,Z878⟩,⟨(R (R Z1972 u104 104) u110 110),Z6024,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3302 126),(R Z7408 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4660 u117 117)⟩,⟨⟨(R u56 Z1200 56),Z5447,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u62 Z2368 62),Z6529,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3632,Z7615,Z3632,Z3632⟩,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z5120 u84 84),Z288,Z288⟩,⟨Z1637,(R Z5634 u117 117),Z1637,Z1637⟩,⟨Z2681,Z6868,Z2681,Z2681⟩,Z4068⟩,⟨⟨Z631,(R Z5238 u107 107),Z631,Z631⟩,⟨Z1820,(R (R Z5803 u107 107) u117 117),Z1820,Z1820⟩,⟨(R u121 Z2962 121),(R Z7191 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4364⟩,⟨⟨Z926,(R Z5350 u90 90),Z926,Z926⟩,⟨(R u57 Z2095 57),Z6200,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7475 u80 80),Z3352,Z3352⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨(R u121 Z1280 121),(R Z5482 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6719 u85 85),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3677,(R Z7695 u28 28),Z3677,Z3677⟩,(R Z5004 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5011 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5493 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2515 57),Z6740,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,Z7727,Z3716,Z3716⟩⟩,⟨⟨Z293,(R Z5127 u84 84),Z293,Z293⟩,⟨(R Z1653 u80 80),(R Z5643 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2686,Z6884,Z2686,Z2686⟩,(R Z4108 u117 117)⟩,⟨⟨Z652,Z5245,Z652,Z652⟩,⟨Z1827,(R Z5817 u109 109),Z1827,Z1827⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7216,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4392 u109 109)⟩,⟨⟨Z958,(R Z5356 u90 90),Z958,Z958⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6236 u80 80),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3373,Z7490,Z3373,Z3373⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1389,Z5536,Z1389,Z1389⟩,⟨Z2584,(R Z6779 u80 80),Z2584,Z2584⟩,⟨Z3778,(R Z7763 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5158 u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),(R Z5680 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6934 u80 80) u85 85),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5267 u63 63) u127 127),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R Z1865 u104 104),(R (R Z5846 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7261,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4496⟩,⟨⟨(R Z996 u28 28),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2242,(R Z6324 u80 80),Z2242,Z2242⟩,⟨Z3509,(R Z7527 u28 28),Z3509,Z3509⟩,Z4926⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5073 u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1497 u85 85),(R Z5577 u117 117),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2623,Z6816,Z2623,Z2623⟩,⟨Z3833,Z7817,Z3833,Z3833⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u106 Z1746 106),(R Z5719 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7032,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨Z1115,Z5420,Z1115,Z1115⟩,⟨(R u76 Z2287 76),(R (R Z6456 u28 28) u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3572,(R Z7591 u28 28),Z3572,Z3572⟩,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z5097 u84 84),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5606,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2666,(R Z6845 u28 28),Z2666,Z2666⟩,Z3874⟩,⟨⟨(R u76 Z588 76),Z5208,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5746 u63 63) u127 127),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u57 Z2946 57),(R Z7130 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨Z884,(R Z5333 u90 90),Z884,Z884⟩,⟨(R u71 Z2018 71),(R Z6056 u85 85),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7442 u80 80),Z3318,Z3318⟩,Z4674⟩,⟨⟨(R (R Z1232 u87 87) u120 120),(R Z5456 u109 109),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z6555 u28 28),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3642,Z7631,Z3642,Z3642⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1363 u28 28),(R (R Z5502 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2524 57),Z6751,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3729,(R Z7738 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z297,(R Z5133 u84 84),Z297,Z297⟩,⟨(R Z1657 u80 80),(R (R Z5652 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2706,(R Z6891 u28 28),Z2706,Z2706⟩,(R Z4124 u84 84)⟩,⟨⟨Z659,(R Z5250 u109 109),Z659,Z659⟩,⟨(R u40 Z1835 40),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u57 Z3022 57),Z7223,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4416⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5364 u90 90) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u106 Z2177 106),(R Z6248 u85 85),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3413,Z7494,Z3413,Z3413⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5050 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z1426 76),(R (R Z5551 u107 107) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2592,(R Z6794 u85 85),Z2592,Z2592⟩,⟨Z3786,(R Z7768 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5165 u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1706,(R Z5689 u117 117),Z1706,Z1706⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6943 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5281 u107 107) u117 117),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R Z1869 u104 104),(R Z5853 u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3115,Z7276,Z3115,Z3115⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2259,Z6352,Z2259,Z2259⟩,⟨Z3519,Z7561,Z3519,Z3519⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5077 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1535 126),Z5587,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2635,(R Z6820 u85 85),Z2635,Z2635⟩,⟨Z3840,Z7829,Z3840,Z3840⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u106 Z1753 106),(R Z5726 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z7046,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,(R Z4256 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5312 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z5988,Z1931,Z1931⟩,⟨(R u126 Z3195 126),(R (R Z7333 u28 28) u85 85),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4644 u109 109)⟩,⟨⟨(R Z1126 u85 85),(R Z5427 u117 117),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z2318,(R Z6495 u28 28),Z2318,Z2318⟩,⟨Z3613,(R Z7596 u28 28),Z3613,Z3613⟩,Z4960⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5107 u84 84) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1614,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1614,Z1614⟩,⟨(R u56 Z2671 56),Z6856,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3878⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5216,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1813 u107 107),(R (R Z5790 u107 107) u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2955 121),Z7156,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4334 u107 107)⟩,⟨⟨Z909,(R Z5340 u90 90),Z909,Z909⟩,⟨(R u71 Z2023 71),Z6172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z7458 u80 80),Z3326,Z3326⟩,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u57 Z1242 57),Z5462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2461,(R Z6564 u28 28),Z2461,Z2461⟩,⟨Z3649,(R Z7665 u85 85),Z3649,Z3649⟩,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5032 u109 109) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1373,Z5521,Z1373,Z1373⟩,⟨(R u121 Z2547 121),Z6760,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,(R Z7745 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5140 u84 84) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1666 1),Z5657,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6902 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4136 u84 84)⟩,⟨⟨Z670,(R Z5254 u117 117),Z670,Z670⟩,⟨Z1847,(R (R Z5828 u109 109) u117 117),Z1847,Z1847⟩,⟨(R u121 Z3046 121),Z7242,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4450⟩,⟨⟨Z976,(R Z5368 u90 90),Z976,Z976⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6268,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3458,Z7513,Z3458,Z3458⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5058 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5562 u109 109) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2607 u122 122),Z6799,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3805,Z7781,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u42 42),Z5696,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 Z2790 62),Z6953,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R Z5288 u109 109) u117 117),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R Z3119 u122 122),Z7289,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4540 u117 117)⟩,⟨⟨Z1079,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨(R u106 Z2279 106),Z6408,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3530,(R Z7577 u85 85),Z3530,Z3530⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5082 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u126 Z1546 126),Z5593,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2649,Z6830,Z2649,Z2649⟩,⟨Z3860,Z7838,Z3860,Z3860⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5197 u90 90),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1757,Z5732,Z1757,Z1757⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z7070 u80 80) u85 85),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z875,(R Z5316 u90 90),Z875,Z875⟩,⟨Z1949,Z6004,Z1949,Z1949⟩,⟨(R u126 Z3203 126),(R Z7400 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4654⟩,⟨⟨Z1193,(R (R Z5442 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u62 Z2358 62),Z6512,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3617,Z7604,Z3617,Z3617⟩,Z4968⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5116 u84 84),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5630 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2678 56),Z6865,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z4056⟩,⟨⟨Z599,Z5224,Z599,Z599⟩,⟨(R Z1817 u107 107),(R (R Z5798 u107 107) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2959 121),Z7175,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4348⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5345 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6188 u85 85),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3335,(R Z7470 u80 80),Z3335,Z3335⟩,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u121 Z1276 121),(R Z5475 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2477 u64 64),Z6644,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3665,(R Z7691 u28 28),Z3665,Z3665⟩,(R Z4998 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5037,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1381,(R (R Z5531 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2567,Z6768,Z2567,Z2567⟩,⟨Z3762,(R Z7752 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5144 u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1692 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z6919,Z2735,Z2735⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5261,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1858,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1858,Z1858⟩,⟨Z3071,(R Z7250 u28 28),Z3071,Z3071⟩,(R Z4478 u107 107)⟩,⟨⟨Z983,(R (R (R Z5382 u90 90) u107 107) u109 109),Z983,Z983⟩,⟨Z2198,(R (R Z6304 u80 80) u85 85),Z2198,Z2198⟩,⟨Z3493,Z7518,Z3493,Z3493⟩,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5067 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1470 u30 30),(R (R Z5571 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2612 u122 122),(R Z6808 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3827,Z7806,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u106 Z1740 106),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2818 126),(R Z6993 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4212⟩,⟨⟨Z811,(R Z5294 u117 117),Z811,Z811⟩,⟨(R Z1920 u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3124,Z7307,Z3124,Z3124⟩,(R Z4600 u107 107)⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6416,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3564,Z7586,Z3564,Z3564⟩,(R (R Z4944 u90 90) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5091 u84 84),Z141,Z141⟩,⟨(R u15 Z1559 15),(R Z5600 u109 109),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2662,(R Z6840 u28 28),Z2662,Z2662⟩,Z3864⟩,⟨⟨(R u76 Z581 76),(R Z5202 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1773,(R Z5739 u117 117),Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z7088,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4296 u90 90)⟩,⟨⟨Z879,(R Z5321 u90 90),Z879,Z879⟩,⟨(R (R Z1974 u104 104) u110 110),Z6028,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3303 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4666⟩,⟨⟨Z1222,Z5449,Z1222,Z1222⟩,⟨Z2401,(R Z6536 u28 28),Z2401,Z2401⟩,⟨Z3633,Z7617,Z3633,Z3633⟩,Z4979⟩⟩,⟨⟨⟨Z289,(R Z5121 u84 84),Z289,Z289⟩,⟨Z1639,(R (R Z5637 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2682,Z6871,Z2682,Z2682⟩,Z4080⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5239 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1822,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R Z7195 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u57 Z2097 57),Z6212,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,(R Z7476 u80 80),Z3353,Z3353⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨(R Z1282 u90 90),(R (R Z5484 u109 109) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6720,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3690,(R Z7696 u28 28),Z3690,Z3690⟩,Z5005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5021 u107 107) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1341,(R Z5495 u117 117),Z1341,Z1341⟩,⟨(R u57 Z2516 57),Z6741,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3722,(R Z7733 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z294,(R (R Z5129 u84 84) u107 107),Z294,Z294⟩,⟨Z1654,(R (R Z5646 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2694,Z6885,Z2694,Z2694⟩,Z4116⟩,⟨⟨Z653,(R (R Z5246 u63 63) u127 127),Z653,Z653⟩,⟨(R u40 Z1829 40),(R Z5818 u109 109),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩,Z4396⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5358 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6240,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3375,(R Z7491 u28 28),Z3375,Z3375⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5043 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1390,(R Z5538 u117 117),Z1390,Z1390⟩,⟨Z2585,(R Z6782 u80 80),Z2585,Z2585⟩,⟨Z3780,(R Z7764 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5159 u84 84) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1701 65),(R (R Z5683 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2777 62),(R Z6935 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R Z5277 u107 107) u109 109),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R Z1866 u104 104),(R Z5848 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3104,Z7262,Z3104,Z3104⟩,(R Z4500 u117 117)⟩,⟨⟨Z1032,(R (R Z5390 u90 90) u109 109),Z1032,Z1032⟩,⟨Z2247,(R Z6328 u80 80),Z2247,Z2247⟩,⟨Z3512,(R Z7528 u28 28),Z3512,Z3512⟩,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5074 u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1498 u85 85),(R (R Z5580 u63 63) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2625,Z6817,Z2625,Z2625⟩,⟨Z3835,Z7822,Z3835,Z3835⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5183 u84 84) u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u106 Z1749 106),(R (R Z5721 u107 107) u117 117),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z7037,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z4248⟩,⟨⟨(R u65 Z845 65),(R (R Z5302 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1925 40),(R Z5972 u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 Z3181 62),Z7325,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4624 u109 109)⟩,⟨⟨(R Z1123 u85 85),(R Z5423 u109 109),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u76 Z2288 76),(R Z6460 u85 85),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3574,(R Z7593 u28 28),Z3574,Z3574⟩,Z4955⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5098 u84 84) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5607 u63 63) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u56 Z2667 56),(R Z6846 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3875⟩,⟨⟨(R u76 Z592 76),Z5211,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1792,(R Z5748 u117 117),Z1792,Z1792⟩,⟨(R u57 Z2947 57),(R Z7135 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4316⟩,⟨⟨Z885,(R Z5335 u90 90),Z885,Z885⟩,⟨(R u71 Z2019 71),Z6087,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R (R Z7450 u28 28) u80 80),Z3319,Z3319⟩,(R Z4680 u117 117)⟩,⟨⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5457,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R Z6556 u28 28),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127)⟩,⟨Z3644,(R (R Z7633 u28 28) u85 85),Z3644,Z3644⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5029 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),Z6753,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3730,(R Z7741 u28 28),Z3730,Z3730⟩⟩,⟨⟨Z298,(R Z5136 u84 84),Z298,Z298⟩,⟨(R Z1658 u80 80),(R Z5654 u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2713 u120 120),Z6892,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z663,Z5251,Z663,Z663⟩,⟨(R u40 Z1836 40),(R (R Z5824 u109 109) u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z3032 57),Z7224,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z971,(R (R Z5365 u90 90) u109 109),Z971,Z971⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6252,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3415,Z7499,Z3415,Z3415⟩,(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1427,(R Z5552 u107 107),Z1427,Z1427⟩,⟨Z2596,Z6795,Z2596,Z2596⟩,⟨Z3789,Z7778,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5166 u84 84) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z5691,Z1712,Z1712⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6945 u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5283 u107 107),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R Z1870 u104 104),Z5855,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z3116,Z7277,Z3116,Z3116⟩,(R Z4524 u109 109)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5397 u90 90),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6357,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3521,(R (R Z7568 u28 28) u85 85),Z3521,Z3521⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1536 126),(R Z5589 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2643,(R Z6822 u85 85),Z2643,Z2643⟩,⟨Z3854,Z7830,Z3854,Z3854⟩⟩,⟨⟨(R u106 Z484 106),(R Z5193 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1754,(R (R Z5728 u109 109) u117 117),Z1754,Z1754⟩,⟨(R u56 Z2885 56),Z7055,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4260 u90 90)⟩,⟨⟨(R Z859 u85 85),(R Z5313 u90 90),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u40 Z1935 40),(R Z5992 u28 28),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u126 Z3197 126),(R Z7359 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z1127 u85 85),(R (R Z5430 u63 63) u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2320,(R Z6496 u28 28),Z2320,Z2320⟩,⟨Z3614,Z7598,Z3614,Z3614⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5111 u84 84) u117 117),Z247,Z247⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5625 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),Z6859,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3879⟩,⟨⟨(R u76 Z596 76),(R Z5218 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1814,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1814,Z1814⟩,⟨(R u121 Z2956 121),Z7168,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4340 u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5341 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z2041 40),(R Z6176 u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3327,(R Z7464 u80 80),Z3327,Z3327⟩,(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5463 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u40 Z2463 40),Z6576,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3651,(R Z7672 u85 85),Z3651,Z3651⟩,(R Z4994 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5034 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1374,(R Z5524 u109 109),Z1374,Z1374⟩,⟨(R u121 Z2548 121),Z6761,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R Z7746 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z326 71),(R Z5141 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1668 1),Z5658,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6906,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z676 u30 30),(R (R Z5257 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1848,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1848,Z1848⟩,⟨(R u121 Z3048 121),Z7244,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4464⟩,⟨⟨Z977,(R (R Z5369 u90 90) u117 117),Z977,Z977⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6272,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3470,Z7514,Z3470,Z3470⟩,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5059 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1447,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1447,Z1447⟩,⟨(R Z2608 u122 122),Z6804,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3806,Z7791,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z427 65),(R Z5172 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1735,(R (R Z5697 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u62 Z2792 62),(R Z6961 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4196⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5290 u109 109),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R (R Z1895 u5 5) u39 39),(R (R Z5862 u63 63) u127 127),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R Z3120 u122 122),(R Z7294 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4548⟩,⟨⟨Z1082,(R (R Z5404 u90 90) u117 117),Z1082,Z1082⟩,⟨(R u106 Z2280 106),(R Z6409 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3531,(R Z7578 u28 28),Z3531,Z3531⟩,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5086 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1553,(R Z5594 u117 117),Z1553,Z1553⟩,⟨Z2658,Z6831,Z2658,Z2658⟩,⟨Z3861,Z7849,Z3861,Z3861⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5199 u90 90) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u106 Z1758 106),(R Z5734 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7073 u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z876,(R (R Z5318 u90 90) u107 107),Z876,Z876⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u126 Z3208 126),(R Z7403 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4656⟩,⟨⟨(R u56 Z1195 56),Z5443,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u62 Z2362 62),Z6521,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3619,Z7612,Z3619,Z3619⟩,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5118 u84 84) u107 107),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1633,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1633,Z1633⟩,⟨(R u56 Z2679 56),Z6866,(R u56 Z2679 56),(R u56 Z2679 56)⟩,(R Z4060 u90 90)⟩,⟨⟨Z609,(R Z5231 u117 117),Z609,Z609⟩,⟨Z1818,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2960 121),Z7179,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4352⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5346 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6192,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨Z3341,(R Z7471 u80 80),Z3341,Z3341⟩,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u121 Z1277 121),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6713,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3668,(R Z7693 u28 28),Z3668,Z3668⟩,(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5038 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1384,(R Z5533 u107 107),Z1384,Z1384⟩,⟨Z2570,Z6770,Z2570,Z2570⟩,⟨Z3763,(R Z7753 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z363 71),(R Z5146 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1694 65),(R Z5674 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2740,(R Z6920 u85 85),Z2740,Z2740⟩,(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5262,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1859,(R Z5839 u117 117),Z1859,Z1859⟩,⟨(R Z3092 u64 64),(R Z7254 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4486⟩,⟨⟨Z986,(R (R Z5383 u90 90) u107 107),Z986,Z986⟩,⟨Z2207,(R Z6308 u80 80),Z2207,Z2207⟩,⟨Z3498,Z7519,Z3498,Z3498⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5069 u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1472 u30 30),(R Z5573 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2613,Z6809,Z2613,Z2613⟩,⟨Z3829,Z7812,Z3829,Z3829⟩⟩,⟨⟨Z440,(R Z5178 u84 84),Z440,Z440⟩,⟨Z1741,(R (R Z5707 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2825,(R Z6995 u28 28),Z2825,Z2825⟩,(R Z4224 u109 109)⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5890,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7308 u85 85),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4602 u107 107)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5413 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6440,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3566,(R Z7588 u28 28),Z3566,Z3566⟩,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R (R Z5093 u84 84) u107 107),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1580,Z5601,Z1580,Z1580⟩,⟨Z2663,(R Z6841 u28 28),Z2663,Z2663⟩,Z3866⟩,⟨⟨(R u76 Z582 76),(R (R Z5204 u90 90) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1779,Z5741,Z1779,Z1779⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4306 u90 90)⟩,⟨⟨Z880,(R (R (R Z5326 u63 63) u90 90) u127 127),Z880,Z880⟩,⟨(R Z1975 u110 110),Z6032,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3306 126),(R (R Z7423 u80 80) u85 85),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4668⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R Z5450 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2402,(R Z6544 u28 28),Z2402,Z2402⟩,⟨Z3635,Z7622,Z3635,Z3635⟩,Z4980⟩⟩,⟨⟨⟨Z290,(R (R Z5123 u84 84) u117 117),Z290,Z290⟩,⟨Z1641,(R Z5639 u117 117),Z1641,Z1641⟩,⟨(R u56 Z2683 56),Z6878,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4096⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5240,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u40 Z1823 40),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7202,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5352 u90 90),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u57 Z2099 57),Z6224,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R Z7484 u80 80),Z3355,Z3355⟩,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2507,Z6724,Z2507,Z2507⟩,⟨Z3691,Z7698,Z3691,Z3691⟩,Z5006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5023 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨(R u57 Z2518 57),Z6745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,(R Z7734 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z295,(R Z5131 u84 84),Z295,Z295⟩,⟨(R Z1655 u80 80),(R Z5648 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2695,(R Z6886 u80 80),Z2695,Z2695⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z654,Z5247,Z654,Z654⟩,⟨(R u40 Z1830 40),(R (R Z5819 u109 109) u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3020 57),Z7218,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4400⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5361 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u106 Z2164 106),Z6244,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3376,Z7492,Z3376,Z3376⟩,(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5045,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1391,Z5540,Z1391,Z1391⟩,⟨Z2586,(R Z6789 u80 80),Z2586,Z2586⟩,⟨Z3783,(R Z7765 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1703 65),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2780 62),(R Z6937 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5278 u107 107),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R Z1867 u104 104),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3105,Z7271,Z3105,Z3105⟩,Z4506⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5391 u90 90) u109 109),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2248,(R Z6340 u80 80),Z2248,Z2248⟩,⟨Z3515,(R Z7529 u28 28),Z3515,Z3515⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5075 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1499 u85 85),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2632,(R Z6818 u85 85),Z2632,Z2632⟩,⟨Z3837,Z7827,Z3837,Z3837⟩⟩,⟨⟨(R u76 Z477 76),(R Z5185 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1750,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1750,Z1750⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7038 u80 80),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z5308 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1926 40),Z5976,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u62 Z3191 62),Z7330,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R Z1124 u85 85),Z5424,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2310,(R Z6468 u85 85),Z2310,Z2310⟩,⟨Z3589,(R Z7594 u28 28),Z3589,Z3589⟩,(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5100 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5618 u107 107),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2668,(R Z6847 u28 28),Z2668,Z2668⟩,Z3876⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5213 u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1794,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1794,Z1794⟩,⟨(R u57 Z2948 57),Z7145,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4318⟩,⟨⟨Z887,(R Z5338 u90 90),Z887,Z887⟩,⟨(R u71 Z2021 71),Z6108,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R (R Z7451 u28 28) u80 80),Z3321,Z3321⟩,Z4686⟩,⟨⟨Z1235,Z5458,Z1235,Z1235⟩,⟨Z2454,(R Z6559 u28 28),Z2454,Z2454⟩,⟨Z3645,(R Z7634 u85 85),Z3645,Z3645⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5030 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1368,(R (R Z5508 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2541 121),Z6755,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,(R Z7742 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1659,(R Z5655 u109 109),Z1659,Z1659⟩,⟨(R (R Z2714 u84 84) u120 120),Z6895,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z665,Z5252,Z665,Z665⟩,⟨(R u40 Z1837 40),(R Z5826 u109 109),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z3033 57),Z7240,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4422⟩,⟨⟨Z973,(R Z5366 u90 90),Z973,Z973⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6256 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3417,(R Z7503 u85 85),Z3417,Z3417⟩,(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5056 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z1430 76),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2602,(R Z6796 u28 28),Z2602,Z2602⟩,⟨Z3801,Z7779,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1718,(R (R Z5692 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6948,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1871,(R (R Z5856 u63 63) u127 127),Z1871,Z1871⟩,⟨Z3117,Z7287,Z3117,Z3117⟩,Z4528⟩,⟨⟨Z1076,(R (R Z5399 u90 90) u117 117),Z1076,Z1076⟩,⟨(R (R Z2266 u12 12) u42 42),Z6359,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3524,(R Z7571 u85 85),Z3524,Z3524⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1541 126),Z5591,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2645,(R Z6826 u85 85),Z2645,Z2645⟩,⟨Z3858,Z7831,Z3858,Z3858⟩⟩,⟨⟨(R u15 Z512 15),(R Z5194 u90 90),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u106 Z1755 106),(R Z5730 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7056 u85 85),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,(R Z4264 u90 90)⟩,⟨⟨Z864,(R Z5314 u90 90),Z864,Z864⟩,⟨(R u40 Z1937 40),Z5996,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3199 126),Z7367,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z1128,Z5432,Z1128,Z1128⟩,⟨(R u62 Z2351 62),Z6500,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3615,Z7601,Z3615,Z3615⟩,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5113 u84 84),Z267,Z267⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5626 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2673 56),Z6861,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3881⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5220,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1815 u107 107),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2957 121),(R Z7173 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4342⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5343 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6180,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3331,(R Z7465 u80 80),Z3331,Z3331⟩,(R Z4696 u117 117)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5473 u107 107) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u40 Z2469 40),Z6580,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3661,(R Z7689 u28 28),Z3661,Z3661⟩,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1375,Z5525,Z1375,Z1375⟩,⟨Z2560,Z6765,Z2560,Z2560⟩,⟨Z3739,(R Z7750 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z329 71),(R Z5142 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1672 1),(R Z5659 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2725,Z6916,Z2725,Z2725⟩,(R Z4144 u84 84)⟩,⟨⟨Z683,(R Z5259 u107 107),Z683,Z683⟩,⟨Z1853,(R (R Z5833 u109 109) u117 117),Z1853,Z1853⟩,⟨(R u121 Z3059 121),Z7246,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z980,(R Z5371 u90 90),Z980,Z980⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨Z3472,Z7515,Z3472,Z3472⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5060 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1461,Z5566,Z1461,Z1461⟩,⟨(R Z2610 u122 122),(R Z6806 u85 85),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3823,Z7796,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5174 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1736 u42 42),(R (R Z5701 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2815 126),Z6964,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4200⟩,⟨⟨Z774,(R (R (R Z5291 u63 63) u109 109) u127 127),Z774,Z774⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R Z3121 u122 122),(R (R Z7295 u80 80) u85 85),(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4594 u107 107)⟩,⟨⟨Z1088,(R Z5406 u90 90),Z1088,Z1088⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6411 u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3534,Z7579,Z3534,Z3534⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1554,(R (R Z5597 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2660,Z6832,Z2660,Z2660⟩,⟨Z3862,Z7852,Z3862,Z3862⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5200 u90 90) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨(R u57 Z2938 57),(R Z7076 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4290 u90 90)⟩,⟨⟨Z877,(R (R Z5319 u90 90) u109 109),Z877,Z877⟩,⟨(R (R Z1971 u104 104) u110 110),Z6020,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7405 u80 80),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,(R Z4658 u117 117)⟩,⟨⟨(R u56 Z1197 56),(R Z5445 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 Z2364 62),Z6524,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3620,Z7614,Z3620,Z3620⟩,Z4972⟩⟩,⟨⟨⟨Z287,(R (R Z5119 u84 84) u109 109),Z287,Z287⟩,⟨Z1634,Z5632,Z1634,Z1634⟩,⟨Z2680,Z6867,Z2680,Z2680⟩,Z4064⟩,⟨⟨(R u15 Z615 15),(R (R Z5234 u63 63) u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u40 Z1819 40),(R Z5802 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2961 121),Z7185,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4356 u117 117)⟩,⟨⟨Z917,(R Z5347 u90 90),Z917,Z917⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨Z3351,(R Z7473 u80 80),Z3351,Z3351⟩,(R Z4716 u117 117)⟩,⟨⟨(R u121 Z1279 121),(R Z5481 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6717,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3675,(R Z7694 u28 28),Z3675,Z3675⟩,(R Z5003 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5040,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1385,(R Z5534 u109 109),Z1385,Z1385⟩,⟨Z2581,Z6772,Z2581,Z2581⟩,⟨Z3775,(R Z7755 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1695 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2744,Z6921,Z2744,Z2744⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R Z703 u110 110),(R Z5264 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1860,Z5841,Z1860,Z1860⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7255 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4490⟩,⟨⟨Z989,(R (R Z5384 u90 90) u107 107),Z989,Z989⟩,⟨Z2210,(R (R Z6312 u28 28) u80 80),Z2210,Z2210⟩,⟨Z3500,Z7520,Z3500,Z3500⟩,Z4922⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5071 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1495 u85 85),Z5575,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2619,Z6811,Z2619,Z2619⟩,⟨Z3830,Z7813,Z3830,Z3830⟩⟩,⟨⟨Z446,(R (R Z5179 u84 84) u117 117),Z446,Z446⟩,⟨(R u106 Z1743 106),(R (R Z5717 u107 107) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2826 56),(R Z6997 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4228⟩,⟨⟨(R u1 Z817 1),(R (R Z5297 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5902,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7309,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R Z1102 u30 30),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2285,Z6445,Z2285,Z2285⟩,⟨Z3568,(R Z7589 u28 28),Z3568,Z3568⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5095 u84 84),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5602,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2664,(R Z6842 u28 28),Z2664,Z2664⟩,Z3868⟩,⟨⟨(R u76 Z586 76),(R Z5206 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5742 u63 63) u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z2944 57),Z7100,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4308 u90 90)⟩,⟨⟨Z881,(R Z5327 u90 90),Z881,Z881⟩,⟨(R (R Z1976 u104 104) u110 110),Z6040,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7436 u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5453 u63 63) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),(R Z6548 u28 28),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3639,Z7627,Z3639,Z3639⟩,(R Z4982 u107 107)⟩⟩,⟨⟨⟨Z291,(R Z5125 u84 84),Z291,Z291⟩,⟨Z1643,Z5641,Z1643,Z1643⟩,⟨(R u56 Z2684 56),Z6879,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z4100⟩,⟨⟨(R Z650 u109 109),Z5241,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u40 Z1824 40),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7203 u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4380⟩,⟨⟨(R Z941 u3 3),(R (R Z5354 u90 90) u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u57 Z2102 57),Z6228,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,(R Z7486 u80 80),Z3359,Z3359⟩,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5488,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7705,Z3696,Z3696⟩,Z5007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25653 ok25653)
