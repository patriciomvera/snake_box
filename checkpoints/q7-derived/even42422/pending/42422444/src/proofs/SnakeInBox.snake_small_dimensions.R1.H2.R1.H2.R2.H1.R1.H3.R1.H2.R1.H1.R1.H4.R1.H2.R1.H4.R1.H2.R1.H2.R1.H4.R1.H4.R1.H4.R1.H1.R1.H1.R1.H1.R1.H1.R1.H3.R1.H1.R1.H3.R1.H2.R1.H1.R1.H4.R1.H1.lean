import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s31625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 891817185193279550) (lf 57349)) (node (lf 10846928735012479320070) (lf 16643981388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119860593516682) (lf 1144050653250650218) (lf 119860593516682) (lf 119860593516682)) (node (lf 2007251) (lf 7231817308207136849932) (lf 2007251) (lf 2007251))) (node (node (lf 109960827576452) (lf 1035922481624170540) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452267) (lf 981879282807259180) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 1130514567479771162) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204310388959) (lf 909808493555613716) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403111059) (lf 1144050654123114616) (lf 10403111059) (lf 10403111059)) (node (lf 105565801250972) (lf 9372062982216054931510) (lf 105565801250972) (lf 105565801250972)) (node (lf 1810589) (lf 16845176912) (lf 1810589) (lf 1810589)) (node (lf 3375405) (lf 882787995705966614) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 981870486714236956) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 9150620998433449492552) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 891813892429758502) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138823) (lf 85771235803164) (lf 1071967769371410506) (lf 1138823)) (node (lf 7181000739) (lf 126458467762266) (lf 7181000739) (lf 7181000739)) (node (lf 5436465223) (lf 1130511267736879112) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 1035933476740448320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460881) (lf 7379562420672666271798) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215052822) (lf 16442523680) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3514795) (lf 909828289731313684) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 7822194192156302082076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144030826654) (lf 1144019866924712000) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1144036915530023070) (lf 828743704423596040) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506485) (lf 855785094605422618) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 9372062967922403770396) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 139646433149004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621353597059760200) (lf 972878683709308936) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3318163) (lf 101166479114282) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 12885426187) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 819749697295401004) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 1103486371706159116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 891789699013197836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 7114162187) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 954863182198439990) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 138000118644778) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 909808493958610964) (lf 3244303) (lf 3244303))) (node (node (lf 100066162565254) (lf 7822284264148849655836) (lf 100066162565254) (lf 100066162565254)) (node (lf 869299194305118384) (lf 1035933474525855808) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1035953273856082082) (lf 7453160220494521352200) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 909835981346619424) (lf 3375425) (lf 3375425))) (node (node (lf 2214846493) (lf 116560447045686) (lf 2214846493) (lf 2214846493)) (node (lf 57729796874311) (lf 1035944469373567060) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693645) (lf 891787499989942280) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 891809490222497840) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7231862348606289805445) (lf 1138794) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 9150485875051465343020) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 134702523662358) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 6272586620770541846548) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 9329000534) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1026920777310191670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 138001460625470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211553) (lf 972859988789952534) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 9371846795140289593372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 9371900862525073948744) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 747672307484590088) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195211) (lf 7305766427282834440228) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 139650862661696) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 9372062998708729348180) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 828743704692031500) (lf 17114718383) (lf 17114718383)) (node (lf 3424633) (lf 108863999836230) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548869) (lf 10470121500) (lf 972881980096708670) (lf 548869)) (node (lf 88859811120685952352403462) (lf 125358553464916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 1130485978969063432) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023635) (lf 7969687071156861091852) (lf 2023635) (lf 2023635))) (node (node (lf 352267) (lf 1116987274916986924) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1144008871808516140) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 134701180551200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555360443678910) (lf 7010501419716539875348) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 8043681241621995257920) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418639) (lf 5682227753418909384712) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506477) (lf 891795196571336726) (lf 3506477) (lf 3506477))) (node (node (lf 10478164982626875817996) (lf 1116978477548617756) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1026937276696404162) (lf 116554004594764) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726941351) (lf 828755799051681800) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 999900283486847014) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204363) (lf 1035913685531148316) (lf 1204363) (lf 1204363)) (node (lf 95669055742090) (lf 126459138850916) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 1130522262853320712) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 855785093665898508) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 109960491614280) (lf 95118293049477) (lf 95118293049477)) (node (lf 100067571941522) (lf 8412580088802280210486) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973401685) (lf 1130507971080994852) (lf 5973401685) (lf 5973401685)) (node (lf 3211529) (lf 101165002719252) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747780) (lf 9150359765465805717532) (lf 116558702747780) (lf 116558702747780)) (node (lf 9371810785588483047582) (lf 8486457142587358347328) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1818844) (lf 7453151213295266594824) (lf 1818844) (lf 1818844)) (node (lf 3424567) (lf 972862188887408666) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 11543347244) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 1117012562409111628) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930564976683) (lf 7305766411889671651336) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 972870984980430890) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 14227767303) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010118275088) (lf 137998641659924) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 206716307161192) (lf 675621310113693716) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695879) (lf 116557561380948) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 1035927976699068470) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 138001461477438) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 81370840432660) (lf 3227927) (lf 3227927))) (node (node (lf 5972877333) (lf 8486367050803601473564) (lf 5972877333) (lf 5972877333)) (node (lf 106115490054320) (lf 109956934762568) (lf 106115490054320) (lf 106115490054320)) (node (lf 59930162520133) (lf 675614717875765256) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 118754235842592) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 12214681654) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 8412697198885266473044) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 909801898499457032) (lf 1941677) (lf 1941677)) (node (lf 3309935) (lf 909831590682116158) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 17046790270) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 981879282807177260) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 1130514567211335702) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007261) (lf 7231817312605183361044) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 119853881704459) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 1144014369366655030) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 1130514570298343492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326241) (lf 828753600967917590) (lf 3326241) (lf 3326241))) (node (node (lf 120407194820755) (lf 1026906483658948636) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 109958277021768) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 909801896485847048) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342667) (lf 7305793448880598712356) (lf 3342667) (lf 3342667))) (node (node (lf 3020201989) (lf 119860189937736) (lf 3020201989) (lf 3020201989)) (node (lf 118760746303684) (lf 1035953265466703958) (lf 118760746303684) (lf 118760746303684)) (node (lf 1949932) (lf 7453151215494289850380) (lf 1949932) (lf 1949932)) (node (lf 3539321) (lf 111063023288394) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 864776894657298443) (lf 972885277557784644) (lf 286739)) (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 1130493675550572552) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056371) (lf 855760899175350284) (lf 2056371) (lf 2056371))) (node (node (lf 1400971) (lf 100064886964278) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 9150566939844758159404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 138000520839200) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7305676346494193844244) (lf 3187075) (lf 3187075))) (node (node (lf 5704425491) (lf 119857237147676) (lf 5704425491) (lf 5704425491)) (node (lf 96114251527134608588390430) (lf 9371846814931498893376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658223678075989245982) (lf 7305541231908302716936) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 765696601867157530) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 981870487788011548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 116555346772044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071983720075411622) (lf 7453250292487068925960) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391835) (lf 7305766428382346068006) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 1116978477548142599) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 15435907174) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 101164465848332) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907278172292) (lf 1117002668079775816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 20669825044) (lf 7822320307239519846454) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865737) (lf 1130507971215212582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 855765298430066708) (lf 3178765) (lf 3178765))) (node (node (lf 3691241495) (lf 819740899189112860) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047604256) (lf 1026926274868330560) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 666607518621007880) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 91266444738592) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 125355869110316) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 1144039658134208588) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355938164705535475754) (lf 8781505937789120135176) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539301) (lf 7305766433879904206896) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 1138774) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 9371810775139363586092) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 134700107366420) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 828744804740546580) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7600842271574581133446) (lf 116555346771979) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 954863182332723254) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 134704671424600) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195163) (lf 6125012669280108625942) (lf 3195163) (lf 3195163))) (node (node (lf 2214764553) (lf 900805692481929244) (lf 2214764553) (lf 2214764553)) (node (lf 5570601027) (lf 1117002666804346952) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 6272586614173472079880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 6494019616045590200356) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 12885524544) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 9371927890719907987540) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076833871) (lf 1071931485487693832) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391859) (lf 104465953521726) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 94567328743468) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 1116987273641558060) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 137998776467478) (lf 51132995510293) (lf 51132995510293)) (node (lf 1810621) (lf 7969687075554907602964) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 1117018059967332363) (lf 1204243) (lf 1204243)) (node (lf 4228210715) (lf 9371927874227233570870) (lf 4228210715) (lf 4228210715)) (node (lf 6241869853) (lf 138001997496390) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 101165136740374) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 1144000075715411996) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042054213) (lf 8486484168583169130568) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 7010501413119470108680) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 891802893152731172) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565667) (lf 136352864600136) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1117019159478976598) (lf 1663051) (lf 1663051)) (node (lf 1933488) (lf 666609717644263436) (lf 1933488) (lf 1933488)) (node (lf 3391869) (lf 122058139566174) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 954848888546885639) (lf 8781560015069509140550) (lf 1138821)) (node (lf 1400875) (lf 868438) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 134702523547656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224480056518695862450) (lf 76971182915596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42333143932933) (lf 1116992772475125814) (lf 42333143932933) (lf 42333143932933)) (node (lf 12953460911) (lf 1035922479409578028) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 138001997414432) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7010555462912068419604) (lf 3318163) (lf 3318163))) (node (node (lf 5704491029) (lf 136349911810076) (lf 5704491029) (lf 5704491029)) (node (lf 140200686117039) (lf 1026926274868248640) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 666607513789169672) (lf 17114587343) (lf 17114587343)) (node (lf 3375413) (lf 891797393312579610) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 9371972895929856196636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 125351037157452) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 882806691161735176) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 909818391173873702) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 11543085067) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 17046683754) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 1130488178260787212) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 7305793435686459179020) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 9328836684) (lf 1187979) (lf 1187979)) (node (lf 1396180759832092694) (lf 8486403093894271664182) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 14564368585) (lf 1130512369530224682) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 882786896194338836) (lf 3293453) (lf 3293453))) (node (node (lf 100615985488019) (lf 819740901202378780) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691421881) (lf 8412697187890150195264) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 6493929528659879837704) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 12348882976) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 139649520484396) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 139646433312844) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 882780300735184904) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 7305793455477668479024) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221601413) (lf 15435874315) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 8043681230626878980140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 1103472078725873686) (lf 14698586323) (lf 14698586323)) (node (lf 2089211) (lf 7969669061156398088212) (lf 2089211) (lf 2089211))) (node (node (lf 3288473613) (lf 1144030862913814612) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 954863183674900534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 1103489673596534846) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 101165136347158) (lf 3440925) (lf 3440925))) (node (node (lf 1261056276323008520) (lf 8412616103305648078876) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13356277955) (lf 8412670170690432434248) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422339960868) (lf 7305604282303086018568) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3293511) (lf 855785095276511268) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 1035944469642133588) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718439) (lf 6051198665889813790732) (lf 17114718439) (lf 17114718439)) (node (lf 3539315) (lf 107764488208452) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79174032212100) (lf 94567328825388) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 12544200348022960848916) (lf 1130494776270176282) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826438225983) (lf 101165002129428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 1144040758518464614) (lf 10134659219) (lf 10134659219)) (node (lf 21072527386) (lf 1035927976967716918) (lf 21072527386) (lf 21072527386)) (node (lf 1810651) (lf 138002265931850) (lf 1810651) (lf 1810651)) (node (lf 3195179) (lf 855766397941694486) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 8486457122796149047324) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 8486529204579442917448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427854647335) (lf 6272640657369000624136) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 828759099599880230) (lf 3342673) (lf 3342673))) (node (node (lf 1026915284114751620) (lf 14630469708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1035947768177016922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 203417570787410) (lf 6125012663782550487052) (lf 203417570787410) (lf 203417570787410)) (node (lf 3506557) (lf 882809985938522174) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 891817186803892286) (lf 90117)) (node (lf 10847144907794593103878) (lf 17046683724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860392116362) (lf 1130480481410842632) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007219) (lf 7305604284502109274124) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 94565113888779) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1026915279752052780) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 137999044706330) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310257855) (lf 81369229426708) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 900825483691229248) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1130534363252768862) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 7453376400973216923670) (lf 3391789) (lf 3391789))) (node (node (lf 51129505521677) (lf 1026906483659030556) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111478853765) (lf 1117002666804592712) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 7453232278088559411208) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 909828290939273254) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 981870486713761803) (lf 118754235842640) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 14630600794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017453136398098442) (lf 1116998270033264704) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 864791189114060854) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038389123694614) (lf 16845176864) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 101165002522644) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 774704903586414620) (lf 116558702747794) (lf 116558702747794)) (node (lf 1144019871287656622) (lf 954868679890862144) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14967087321) (lf 7010429355525432049672) (lf 14967087321) (lf 14967087321)) (node (lf 3522869) (lf 909828290133966874) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 100067101294636) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 1026940568519524428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361843598311496) (lf 101164197412872) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3342687) (lf 7453340383171314171946) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 12886040640) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 9371765739143089799212) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 1130507969470382092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 76972793921548) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 9329000524) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 100061330112566) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189259) (lf 1130534359763107882) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260687) (lf 8191264177221939052564) (lf 3260687) (lf 3260687))) (node (node (lf 819742003734659206) (lf 864776896133988380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624304824) (lf 1144019866924957760) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 675614716265152520) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 108857020432416) (lf 3408193) (lf 3408193))) (node (node (lf 4362346527) (lf 119858981978166) (lf 4362346527) (lf 4362346527)) (node (lf 44535120453641) (lf 116555346788436) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 8781541966586139164680) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 96764003221552) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 9371846803936382615596) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 138001058545686) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056413) (lf 6493947549655459119124) (lf 2056413) (lf 2056413))) (node (node (lf 3288604689) (lf 136348770959446) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 1035927976699150390) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1130525565012131902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 82470351667222) (lf 3244321) (lf 3244321))) (node (node (lf 87421711769747) (lf 954848888547278876) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161600707) (lf 981894675970048072) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 101164196823048) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244363) (lf 855774094523088932) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 13422395464) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1026940568519524438) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452495) (lf 7010429357724455305228) (lf 140203773452495) (lf 140203773452495)) (node (lf 3449251) (lf 108864000032838) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 774704900767711243) (lf 891820483728162884) (lf 155659)) (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1130488177992351752) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 747674506507845644) (lf 2023603) (lf 2023603))) (node (node (lf 614411) (lf 1144008872681259052) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 8412697176895033917484) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 137999715434528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443547838) (lf 828753600833699860) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7748434236364146507923) (lf 10469605404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956079) (lf 8486403099391829803072) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364418591) (lf 630578716770140168) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522861) (lf 82470352060438) (lf 3522861) (lf 3522861))) (node (node (lf 10478164980977407000588) (lf 1144000075715493916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 954873085387358340) (lf 981901273039798348) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 7010528434717234380808) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 101166210678822) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335435) (lf 85769020735495) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 15301689444) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 882806691430170636) (lf 8523800679) (lf 8523800679))) (node (node (lf 702640716170477700) (lf 981894679258415176) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2523172) (lf 864791191127326774) (lf 2523172) (lf 2523172)) (node (lf 66526426882121) (lf 1130496976098770982) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 7231979442191768993812) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 9371720694350722990108) (lf 1237015) (lf 1237015)) (node (lf 1144019320927797406) (lf 954868681233039424) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1818840) (lf 666607517010395144) (lf 1818840) (lf 1818840)) (node (lf 3522871) (lf 101166075904032) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 1144034160575987788) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 7453340364479616499720) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 855785096081817648) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 8486367059599694495788) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1103472078591655956) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 6124994653782087483412) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433759) (lf 981901273039798283) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 100062672289846) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 134703463465030) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 972858890352525332) (lf 3277079) (lf 3277079))) (node (node (lf 2214780937) (lf 864776897476165660) (lf 2214780937) (lf 2214780937)) (node (lf 1597507) (lf 981894675969966152) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 8781325793804024987656) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195205) (lf 130849266532384) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 8486484175180238897236) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 972852292208951304) (lf 15906676909) (lf 15906676909)) (node (lf 3342703) (lf 104465953325118) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 1026915279751970860) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076869) (lf 137998776270870) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007229) (lf 7305604288900155785236) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 119856096428122) (lf 11879456909) (lf 11879456909)) (node (lf 16644513974) (lf 8412697182392592056374) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 134703328395332) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 828755799991205910) (lf 3309861) (lf 3309861))) (node (node (lf 711654513434574986) (lf 1035913683047907356) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 1117002666804428872) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 74772159660040) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 882795692287361060) (lf 3457357) (lf 3457357))) (node (node (lf 6778363941) (lf 125357748158536) (lf 6778363941) (lf 6778363941)) (node (lf 110514207752328) (lf 125351439925334) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973843120) (lf 666609716033650700) (lf 15973843120) (lf 15973843120)) (node (lf 3187075) (lf 118759604551760) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 900805696709787676) (lf 107759119499332) (lf 548899)) (node (lf 1035927981061849222) (lf 14630469718) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1130494775062216712) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 882782497342226444) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 1369129474381430800) (lf 1026915280154820652) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775720983) (lf 16443179040) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7453250299084138692628) (lf 3195139) (lf 3195139))) (node (node (lf 237589) (lf 125354795368476) (lf 237589) (lf 237589)) (node (lf 106115691372719) (lf 954868679756578880) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 7453115184498247565320) (lf 14967070927) (lf 14967070927)) (node (lf 3260721) (lf 101165404782618) (lf 3260721) (lf 3260721))) (node (node (lf 990878240020267148) (lf 9150566931048665137180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 1117009263874179148) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108012517094375590) (lf 8191120055436793167880) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440987) (lf 855775194034716710) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7231979437793722482700) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 1144024265575612488) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 900819986804178998) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1130514568285077542) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 7969849205141493235732) (lf 3195149) (lf 3195149))) (node (node (lf 5838725143) (lf 7822239228152575868956) (lf 5838725143) (lf 5838725143)) (node (lf 175926223028272) (lf 105560230510656) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 5682272789415183171592) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 104465953177632) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 126455380754476) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 126450951569484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164705535279146) (lf 7305793433487435923464) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408231) (lf 855780691592855600) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 900814488574951468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 137998642249748) (lf 5839151171) (lf 5839151171)) (node (lf 136905708437688) (lf 7010438369321756573716) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187857) (lf 116557561544788) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 8043735279319965663286) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955624935450) (lf 138003206307928) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277083) (lf 6272586621870053474326) (lf 3277083) (lf 3277083))) (node (node (lf 5972959253) (lf 7822320292945868685340) (lf 5972959253) (lf 5972959253)) (node (lf 5033746499) (lf 1144024264971223112) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206660) (lf 828747002958528520) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211591) (lf 7010528450110397169700) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 116561118134336) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1026937270387376212) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 5534689831825006821388) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424627) (lf 1071961177267748926) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 954857684640038923) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1144008871808434220) (lf 7449600047) (lf 7449600047)) (node (lf 12544200349672429731908) (lf 1130534358420930582) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1126034063100707004) (lf 693635713455046676) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 21072691242) (lf 8486529194683838267446) (lf 21072691242) (lf 21072691242)) (node (lf 6241820749) (lf 1130525565549002822) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 972878684648833046) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 954848888681562140) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042086981) (lf 981894677043822664) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 7231862342004387381256) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 90166933454884) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565637) (lf 139651399532616) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 1144040757645852758) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 8781316788803793485836) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 130854232637544) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 954848888546885643) (lf 972886377069412422) (lf 1204357)) (node (lf 3154485291) (lf 16643981398) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 138001058430984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2040053) (lf 972854491231813644) (lf 2040053) (lf 2040053))) (node (node (lf 42334217805837) (lf 1144014370239397942) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 1116987273641803820) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 138002265882656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 855785094202769428) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200686117023) (lf 1035933474257207360) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 6124985639985762959368) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 84667764310042) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651824268) (lf 1035913683316555804) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 56630687899719) (lf 126450683002956) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 891813890416492552) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211615) (lf 8781559997477323096102) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 139654620758136) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714439) (lf 137998104789004) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 882782498147827724) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 119856096297036) (lf 1302673) (lf 1302673)) (node (lf 1396180759362191382) (lf 900819988146356278) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16711885013) (lf 1130514568553513002) (lf 16711885013) (lf 16711885013)) (node (lf 3326221) (lf 7969876226739257507860) (lf 3326221) (lf 3326221))) (node (node (lf 819742003734659206) (lf 9371765730346996776988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691421873) (lf 981890278997311552) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 828744803935240200) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 104460584468512) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1144050653250650188) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 7453376393276635529224) (lf 7315742821) (lf 7315742821)) (node (lf 3342697) (lf 882802289357127728) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 15436177510) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 8412616112101741101100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 675621314945531924) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 119855827861590) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1130511271360757822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 882787994900365334) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 8486403079600620503068) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8486457146985404858440) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681093) (lf 7453178234893030866952) (lf 130307497681093) (lf 130307497681093)) (node (lf 3342663) (lf 909828290805055524) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 9150621005030519259220) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 6124985642184786214924) (lf 16040911055) (lf 16040911055)) (node (lf 3252619) (lf 972885284000301124) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 981879282806915083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 8486457131592242069548) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429617172) (lf 1130496975293464602) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1720444884563640414) (lf 855765297221861396) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 136347495776267) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 9371981917422762115126) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 1130525565817438282) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 7969849206241004863510) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521691) (lf 954848890023739420) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111478853827) (lf 1026930673317609544) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 828753600028393480) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277139) (lf 7010555472807673069606) (lf 3277139) (lf 3277139))) (node (node (lf 125355399856260) (lf 15301640268) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 1144034160576118874) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 6272586616372495335436) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 7969876249829001691198) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 972881979022901310) (lf 155653)) (node (lf 10847144912192639614982) (lf 14227783764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 1103463281693196296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439))) (node (node (lf 106507) (lf 94567328989228) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 94565114232876) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 137999044902938) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773386943) (lf 972858889278324756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 7822320312737077985344) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 891795194960723990) (lf 3440941) (lf 3440941))) (node (node (lf 10477894764999764770828) (lf 1035913683047989276) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907571875973) (lf 1144024264971468872) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 8191102041038283653128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 101166210482214) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335431) (lf 981870490002604060) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 136354072559706) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1130514566271811592) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 765688907835981836) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720901) (lf 109960491532360) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388643) (lf 864791189785149494) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 138004682096672) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 972878684514615316) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 8412490002516081475612) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287656606) (lf 8043735284817523802176) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14899970264) (lf 7231790284410349322248) (lf 14899970264) (lf 14899970264)) (node (lf 3359031) (lf 101165405175834) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 105564659515436) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 1035947767908483148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598295112) (lf 1071957875511640072) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3514795) (lf 855777393057972266) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 7379562415175108132908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252525584) (lf 1103464382010146836) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 66528440295513) (lf 972854492306014220) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695883) (lf 136347495530503) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 981884780365316150) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278171) (lf 1130507971886301232) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293455) (lf 8781559987581718446100) (lf 3293455) (lf 3293455))) (node (node (lf 2214780949) (lf 8043645193033766928412) (lf 2214780949) (lf 2214780949)) (node (lf 106115624304816) (lf 9372062987713613070400) (lf 106115624304816) (lf 106115624304816)) (node (lf 59930430972003) (lf 7969669054559328321544) (lf 59930430972003) (lf 59930430972003)) (node (lf 3440961) (lf 972886377069330464) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 125356540198966) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 1117009263874195540) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 909801896888844296) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 882809992917844030) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 16643981323) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 954857684640301100) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1130507970141470742) (lf 1744981) (lf 1744981)) (node (lf 2056381) (lf 828747003763834900) (lf 2056381) (lf 2056381))) (node (node (lf 5436088337) (lf 139647305891926) (lf 5436088337) (lf 5436088337)) (node (lf 12886417590) (lf 100062672371766) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 138001460822078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277089) (lf 7010501420816051503126) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 85767678951452) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 1026930672914841672) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 882780298318970888) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260747) (lf 8191210142822503530532) (lf 3260747) (lf 3260747))) (node (node (lf 3020202019) (lf 116561655005256) (lf 3020202019) (lf 3020202019)) (node (lf 119310502125705) (lf 1035947767908483158) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144045712428351662) (lf 7231790286609372577804) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473785) (lf 1071965575314260038) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 7969885260326791331908) (lf 286731)) (node (lf 127005875364007) (lf 14227947604) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 137997836353544) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 765688905285763084) (lf 2056419) (lf 2056419))) (node (node (lf 1155211) (lf 100064886882358) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 8486484153190006341676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 137999849668640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555359906676926) (lf 8781397857995132813332) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 900825485704495168) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913148743045081579550) (lf 6272523563778688778248) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178801) (lf 972859989864153110) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 8412697168098940895260) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 1026937269984591948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846534) (lf 7231889363602151653384) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490135) (lf 1071957877524906022) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 85769020735499) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 136354743648356) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 134699302060040) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 909828289194442764) (lf 8523800663) (lf 8523800663))) (node (node (lf 774698310208405636) (lf 109960491778120) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2523156) (lf 9150449851752004452406) (lf 2523156) (lf 2523156)) (node (lf 5973401673) (lf 134702523793446) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 7305766418486741418004) (lf 3293449) (lf 3293449))) (node (node (lf 3691175955) (lf 7084369465202851627036) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 1802456) (lf 7969660047360073564168) (lf 1802456) (lf 1802456)) (node (lf 3359035) (lf 882795691481792544) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 11543429164) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 125351439925324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830516477995) (lf 855758701360300040) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 101166881767472) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 864785693569187884) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 134702523645972) (lf 5839167571) (lf 5839167571)) (node (lf 206716307046488) (lf 6272568606372032331796) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695903) (lf 981901276328181844) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 1116992771199696950) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 138001998348358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 999880488116797460) (lf 3408153) (lf 3408153))) (node (node (lf 5972959255) (lf 9150449837458353291292) (lf 5972959255) (lf 5972959255)) (node (lf 4765294659) (lf 1026930672914759752) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 693629111553441800) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 981901274113589332) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 74773770665992) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 972881985465417790) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 900814492802809900) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1035922479140929580) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076821) (lf 1130525562327777302) (lf 51133264076821) (lf 51133264076821)) (node (lf 1941725) (lf 7453178241490100633620) (lf 1941725) (lf 1941725))) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 8486484158687564480566) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 134703328591940) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 7010555464011580047382) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 85769021128732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 1144024264971305032) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391796839) (lf 972852292208558088) (lf 65428391796839) (lf 65428391796839)) (node (lf 3490125) (lf 882795693897973796) (lf 3490125) (lf 3490125))) (node (node (lf 6778298373) (lf 126457259802696) (lf 6778298373) (lf 6778298373)) (node (lf 118760746303624) (lf 1144039658134208598) (lf 118760746303624) (lf 118760746303624)) (node (lf 15973843120) (lf 7969660049559096819724) (lf 15973843120) (lf 15973843120)) (node (lf 3219847) (lf 12348883024) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767007469579) (lf 972885278631592004) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 15301640278) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132727140365) (lf 1130496974085505032) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859763) (lf 891789696731185164) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 16845832224) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 765693305882492948) (lf 3252619) (lf 3252619))) (node (node (lf 5704491029) (lf 126454307012636) (lf 5704491029) (lf 5704491029)) (node (lf 106115691372703) (lf 105558888251456) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587355) (lf 5534689829625983565832) (lf 17114587355) (lf 17114587355)) (node (lf 3309873) (lf 855768595756744730) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873428) (lf 9371927859933582409756) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 1144030862041055308) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 765686710423339016) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473755) (lf 855775195645329446) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 1144000075715018763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 139653412798566) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130484879725854732) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 7453340366678639755276) (lf 7986667575) (lf 7986667575))) (node (node (lf 647199) (lf 116557561364556) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 8043681236124437119030) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 134702523826218) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 855765300040679444) (lf 3244301) (lf 3244301))) (node (node (lf 5838921751) (lf 819740899860201500) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028256) (lf 1116998268757917760) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 108863999754272) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 11543593004) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 1144040757645852748) (lf 1646665) (lf 1646665)) (node (lf 13355929156955920744490) (lf 882780299124572168) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457383) (lf 7969849220534656024624) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 15301640203) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 7822320301741961707564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 1130488178931875862) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521802424) (lf 7305586274501646270484) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 8412670160794827784246) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765561280206010400794) (lf 16443179112) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326235) (lf 828747003898052630) (lf 3326235) (lf 3326235))) (node (node (lf 5972860937) (lf 900805693153017884) (lf 5972860937) (lf 5972860937)) (node (lf 5570650179) (lf 954873077937373256) (lf 5570650179) (lf 5570650179)) (node (lf 13134568226422340206628) (lf 7010456377123196321800) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227975) (lf 828759099465662500) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 12885606464) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 9150611997831264501844) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 5682263784414951669772) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473779) (lf 891820490707484740) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9740205138888510980100) (lf 954857688331354156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 954857684774584364) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429731860) (lf 137999044313114) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2089087) (lf 747678904554356756) (lf 2089087) (lf 2089087))) (node (node (lf 5570207763) (lf 126453166194790) (lf 5570207763) (lf 5570207763)) (node (lf 21072691226) (lf 1026920777712959542) (lf 21072691226) (lf 21072691226)) (node (lf 6241820701) (lf 138001997692998) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 101165136936982) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 9150566955237920948296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 7305649318299359805448) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260753) (lf 972867686445547556) (lf 3260753) (lf 3260753))) (node (node (lf 94569074278532) (lf 14227767372) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 8486529214475047567450) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 5682272791614206427148) (lf 974931) (lf 974931)) (node (lf 3441021) (lf 7305793463174249873470) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 108858631127110) (lf 1335429)) (node (lf 7181017131) (lf 17046683734) (lf 7181017131) (lf 7181017131)) (node (lf 1695823) (lf 1130507969201946632) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7010501415318493364236) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 900825483422728203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 1144008871808679980) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 16844980256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 882806691967041556) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 7379472334386467536924) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200551833775) (lf 105560230428736) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612367) (lf 6272559592575707807752) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424565) (lf 972862187813208090) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 9371981903129110954012) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 7114244172) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 909828288926007304) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244383) (lf 855785095679164458) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483101701) (lf 12214951990) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 7379517379178834346028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 1130496974353940492) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 882782499758440460) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433745) (lf 125351037075467) (lf 1433745) (lf 1433745)) (node (lf 105015777091763) (lf 9150485880549023481910) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885001) (lf 138000118448170) (lf 16711885001) (lf 16711885001)) (node (lf 3162383) (lf 891794095449096212) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 7379562406379015110684) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389105) (lf 9371927879724791709760) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 891820483057057824) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 109963377180726) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 981901273039814740) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 891787498379329544) (lf 7315742797) (lf 7315742797)) (node (lf 3359083) (lf 882802290967740464) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 1106026) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 8486403088396713525292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 1130496975025029142) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 693635708623208468) (lf 893021) (lf 893021))) (node (node (lf 2214731785) (lf 119856096297046) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1130512370872401982) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 891795194289324054) (lf 3522845) (lf 3522845))) (node (node (lf 2080612379) (lf 900805694495195164) (lf 2080612379) (lf 2080612379)) (node (lf 14161584323) (lf 954873079279550536) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 693629114774667272) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 101166076461092) (lf 3457353) (lf 3457353))) (node (node (lf 15235080355) (lf 12885770304) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 9371981933915436531796) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 6272559594774731063308) (lf 16040911023) (lf 16040911023)) (node (lf 3375481) (lf 107764488405060) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109960357789828) (lf 981879286095626284) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452199) (lf 954857686116761644) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 1130507970409906202) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563640382) (lf 882786895388737556) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 136348770959466) (lf 12013707411) (lf 12013707411)) (node (lf 12953559197) (lf 1116992771199942710) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 138002266128458) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 855766399552307222) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 9150611991234194735176) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 7010510420318724866056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 855785095410728998) (lf 3375445) (lf 3375445))) (node (node (lf 125355869642884) (lf 15435874380) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 1117018059967381604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 828747003226963980) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 8191237178713918963774) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 104460584615998) (lf 286725)) (node (lf 10847144912193109417990) (lf 119860995244116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1130484879457419272) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 693631313797922828) (lf 2023651) (lf 2023651))) (node (node (lf 221195) (lf 1116987273641295879) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1116987273641639980) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 1130534358689366042) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555360443678942) (lf 81370840039444) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 8523358271) (lf 900825484362317888) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451415) (lf 5534653800828964536328) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 7969885235038023893014) (lf 3457325) (lf 3457325))) (node (node (lf 10478164982626875818004) (lf 85769021210652) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125908377182341) (lf 9372062992111659581512) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 8781397851398063046664) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 972878685722574886) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 1026906483658555403) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 139652607492186) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 137997836746760) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 7010555458514021908492) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 109960223178824) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 8043645207327418089526) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 134702523777060) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 999900282278887444) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 774704904928591900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019871287591070) (lf 8412670166292385923136) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14899970264) (lf 7305577260705321746440) (lf 14899970264) (lf 14899970264)) (node (lf 3408183) (lf 101165405372442) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 119853881704524) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930565173291) (lf 7231979435594699227144) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375461) (lf 8781505956480817807402) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 13422911560) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 864785691555921964) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513254010252492816) (lf 134700106776596) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1693419988264484952) (lf 5682272796012252938260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302663) (lf 136348770959436) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 1026920777310109750) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 134702926594110) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 999880487445594132) (lf 3326223) (lf 3326223))) (node (node (lf 1543675913) (lf 8412580074508629049372) (lf 1543675913) (lf 1543675913)) (node (lf 106115624272048) (lf 954873077803089992) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731139264581) (lf 8191029983444245594120) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522881) (lf 108858631045152) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808796176) (lf 126456051843126) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964745) (lf 1144030862041071700) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 8191264170624869285896) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 891817192172601406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 94563771973676) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 1130512368188047382) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007277) (lf 7010456383720266088468) (lf 2007277) (lf 2007277))) (node (node (lf 5436219409) (lf 1026940571136852058) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 1130534361105285182) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293473) (lf 7231862349700968775702) (lf 3293473) (lf 3293473))) (node (node (lf 120407060603027) (lf 981870486714155036) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1035937872303800392) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 891787497707929608) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293515) (lf 855774096133701668) (lf 3293515) (lf 3293515))) (node (node (lf 6778298403) (lf 13422477384) (lf 6778298403) (lf 6778298403)) (node (lf 119310502109321) (lf 1117012562409111638) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960177) (lf 7305577262904345001996) (lf 16040960177) (lf 16040960177)) (node (lf 3506553) (lf 111063023091786) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 819740903416971292) (lf 891820485338775620) (lf 548875)) (node (lf 819750800901554310) (lf 136353669906516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688525) (lf 1103472077786349576) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056403) (lf 101164465258508) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 954863185889493046) (lf 1269899) (lf 1269899)) (node (lf 1369121227842879504) (lf 981879283881033772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834291348) (lf 138000118136864) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 828755799856988180) (lf 3162371) (lf 3162371))) (node (node (lf 172051) (lf 10469687324) (lf 172051) (lf 172051)) (node (lf 8523341879) (lf 9150485886046581620800) (lf 8523341879) (lf 8523341879)) (node (lf 12913288357382577569822) (lf 7010393326728413020168) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 747682203089240090) (lf 3211569) (lf 3211569))) (node (node (lf 103914386186389) (lf 8486484144393913319452) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670170696942895236) (lf 1035944469373550668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 7305676339897124077576) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 7231979452087373643814) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 85771235967004) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 137997836943368) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 101164465651724) (lf 8523800631) (lf 8523800631))) (node (node (lf 774704907479523466) (lf 1117002667811340360) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 20669825044) (lf 900819986133090358) (lf 20669825044) (lf 20669825044)) (node (lf 8120901719) (lf 138001058676774) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 7453340371076686266388) (lf 3326217) (lf 3326217))) (node (node (lf 5838659603) (lf 7379517370382741323804) (lf 5838659603) (lf 5838659603)) (node (lf 35738356162593) (lf 9371900858127027437632) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 8191020976244990836744) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 101166210138144) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 1117018059967332428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535475786) (lf 855758702970912776) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506533) (lf 7231979457584931782704) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 1106006) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 9150449846254446313516) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 138001058529300) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 6493929535256949604372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695919) (lf 1026937269984591883) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 1144014369366573110) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955625001034) (lf 16443179088) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162395) (lf 693636808134836246) (lf 3162395) (lf 3162395))) (node (node (lf 5972877321) (lf 9371810766343270563868) (lf 5972877321) (lf 5972877321)) (node (lf 5033730115) (lf 109958276939848) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971941) (lf 6125012661583527231496) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342661) (lf 7010510435711887654948) (lf 3342661) (lf 3342661))) (node (node (lf 2886000675) (lf 109964048269376) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 9150566961834990714964) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 972852293282758664) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359091) (lf 999903583229689918) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 94563100622859) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 94565114150956) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 134700241584150) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 693635711844433940) (lf 1941693) (lf 1941693))) (node (node (lf 96766755176584) (lf 125351439925259) (lf 96766755176584) (lf 96766755176584)) (node (lf 16644571321) (lf 981884781439172662) (lf 16644571321) (lf 16644571321)) (node (lf 6241869901) (lf 1130514570432561222) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 855785094336987158) (lf 3211559) (lf 3211559))) (node (node (lf 981871590655615114) (lf 1116978477548535836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530505183301) (lf 8412697192288196706376) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 74773770272776) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 891802891542118436) (lf 3178833) (lf 3178833))) (node (node (lf 10773348923200854310916) (lf 13422641224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118760746287240) (lf 126450951569494) (lf 118760746287240) (lf 118760746287240)) (node (lf 1949872) (lf 8191020978444014092300) (lf 1949872) (lf 1949872)) (node (lf 3375485) (lf 118759604682840) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 85771235721244) (lf 909835983359918150) (lf 1106053)) (node (lf 8486322024707295297670) (lf 15435874390) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 1130500272620437512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1728691) (lf 909804095509102604) (lf 1728691) (lf 1728691))) (node (node (lf 42333143965709) (lf 100064887128118) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 9371972904725949218860) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 138001460477984) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 765693307493105684) (lf 3260675) (lf 3260675))) (node (node (lf 696341) (lf 10469851164) (lf 696341) (lf 696341)) (node (lf 140200686117047) (lf 981890277923455040) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070879) (lf 5682263782215928414216) (lf 14967070879) (lf 14967070879)) (node (lf 3326257) (lf 882790193923620890) (lf 3326257) (lf 3326257))) (node (node (lf 990895282651873420) (lf 1026906484061798428) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 47833655337027) (lf 119852807929932) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 855785093397463048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 7453376409769309945894) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 1144000076588236828) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 16643981418) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1130485979237498892) (lf 16040714443) (lf 16040714443)) (node (lf 17114800375) (lf 855760901994168332) (lf 17114800375) (lf 17114800375))) (node (node (lf 81605370723245044590002182) (lf 5771984907) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396180759832092710) (lf 8412616117599299239990) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 8120901705) (lf 1130507971483648042) (lf 8120901705) (lf 8120901705)) (node (lf 3260685) (lf 7453367392674450538516) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 8486322014807327686684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926222913568) (lf 1144019866924793920) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 6272568599774962565128) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 12348686368) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 136350985551916) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 136347495776332) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 7969876220142187741192) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3228009) (lf 855780693203468336) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074117765) (lf 15301959780) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 900814489246040108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102157552558725185994768402) (lf 137998775877654) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905573990584) (lf 675621313334919188) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214731789) (lf 1144030862041055243) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 8486457137089800208438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 16845832296) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375389) (lf 747680004065984534) (lf 3375389) (lf 3375389))) (node (node (lf 5972959241) (lf 8043681221830785957916) (lf 5972959241) (lf 5972959241)) (node (lf 6644392003) (lf 8043735289215570313288) (lf 6644392003) (lf 6644392003)) (node (lf 13134568224772871192612) (lf 7231817306008113594376) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260743) (lf 7010555471708161441828) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 119859653066816) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 9371972926716181774420) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584176538181550126) (lf 666609712812425228) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506547) (lf 909834889216999492) (lf 3506547) (lf 3506547)))) (node (node (node (lf 110510650499205) (lf 94563771711499) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 12544182333624451366932) (lf 1130493676758532122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975096895) (lf 765693303332274196) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1812127763) (lf 1117019160754192486) (lf 1812127763) (lf 1812127763)) (node (lf 172627486654490) (lf 9371972910223507357750) (lf 172627486654490) (lf 172627486654490)) (node (lf 6241755165) (lf 1130534361642156102) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 7231979443291280621590) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 8412670146501176623132) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 9371927884122838220872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 738665112659066888) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293521) (lf 828755801064947750) (lf 3293521) (lf 3293521))) (node (node (lf 125355869642914) (lf 704588) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 1026940568922259546) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 675616912067182604) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 7453367415764194721854) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 85767678558219) (lf 972886378143219782) (lf 1597573)) (node (lf 7181033515) (lf 125358956118106) (lf 7181033515) (lf 7181033515)) (node (lf 5436465227) (lf 1103489669972656136) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253))) (node (node (lf 81000833945388945089052676) (lf 954868679756480523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 9372062976718496792620) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 138003608223776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 891813891221798932) (lf 3449251) (lf 3449251))) (node (node (lf 85771907383428) (lf 774704902915325980) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200551833759) (lf 1116998268757835840) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612319) (lf 6493920521460625080328) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 1144000075715657756) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 136347495612492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 101164197216264) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 909828291207708714) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 819749695282135084) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 134702523580428) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783927) (lf 891789697402585100) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695889) (lf 125353654517836) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 9371846809433940754486) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006204616) (lf 1130525563669954602) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211535) (lf 891794097059708948) (lf 3211535) (lf 3211535))) (node (node (lf 100065692762246) (lf 864776895462899740) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115557171377) (lf 9371972915721065496640) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 107757508788256) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459926) (lf 12214435894) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852103) (lf 1026937269984608340) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 7969885227341442498568) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 891809488611885104) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 868363) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 900814490588217388) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1130500273559961622) (lf 14698569923) (lf 14698569923)) (node (lf 25502253148) (lf 6125012668180596998164) (lf 25502253148) (lf 25502253148))) (node (node (lf 3288473609) (lf 126453166162006) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 981884780365398070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1130514569895690302) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 82468741054486) (lf 3178785) (lf 3178785))) (node (node (lf 6107144219) (lf 9150485866255372320796) (lf 6107144219) (lf 6107144219)) (node (lf 15235326147) (lf 9150539933640156676168) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 8191047997842755108872) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 7231979450987862016036) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 1144030862041235540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718415) (lf 6493920523659648335884) (lf 17114718415) (lf 17114718415)) (node (lf 3408249) (lf 909835988728627270) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109960827576454) (lf 1026915282369413164) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226795) (lf 9371900847131911159852) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1130512368456482842) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 891794094777696276) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 139647305891946) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 1144014369366818870) (lf 12684992669) (lf 12684992669)) (node (lf 1810645) (lf 1130534361910591562) (lf 1810645) (lf 1810645)) (node (lf 3326251) (lf 7305793441184017317910) (lf 3326251) (lf 3326251))) (node (node (lf 51129237069837) (lf 9371900838335818137628) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377182403) (lf 1035937872572366920) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214755541699262988326) (lf 7231871349203642138632) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391829) (lf 882806693175001126) (lf 3391829) (lf 3391829))) (node (node (lf 1368103) (lf 868428) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 9372063008604333998182) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 7010456379322219577356) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 882809987549134910) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p31625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e42857c5cd0bd51cb6857872c8fc31f8c3f04c498d8a02da42ec65914721994331918106060c1c18789dd13920d141a182e3146e188c624917910ba0ab439187490fd2192c8bdc4a50a59217642e86650cc617f4307810d022e044c0a88a0d122e12340ca819b00b243a40758079181145e68bc90c122f5312632c8a3923020c3c4e4866506060c1c4ee834305c628dc311866318ea43a462b918318920ab407d8723219a1d240db87e90c96129429351838cca198c2fe860f021a045c0898147141a245c606848d0336014c42e9107028e30328c0c65b1446196451c8a190c5a141c33f917f900245f63f9872f05e91dfe3f9877ea2f70514156517985c628dc311814d0c9545de2028cdea2eb08b465b5173865a2bfa8b8c659153a0c1c5264aff8cb22bfc182830f16852bfe32c8aff060e2aaa3a0c7410e5945b6047916ca2df06d4195516d845608a401780cb219943a60d990e8a2d7023c32d80fb031a05c28b4c30f05e91ff63ff87fd2189434663d85ab1901411e8238c0a95234344548516781f644128b2c28922c719842f85161828a301a879c06d037243ca895d12b0bc945660a58c5ca29b453462a819f18ad446614491188d2b088c05b910f0df11a460338267016e1b0434a86f10d7a1a443869158a22b024413f8229045a08bc0e49114a2b319648ac90eaa2bf1f6c37846ab8fb61aaa0a0c06d0281457632d8c2520ee308a8adc0b70d7a1a4436f81c6a2b30acc191832d0525449603280b7224a04da8abc2ab214e0bd28aac7ff0e59454e32d9151812610028a7c2ab2253430432440ad811a02b2359d1290d6545360d081a718e9452e37c9129a2520a3a8a4c7ed0d6533fe67f828ea08317e432f90410f9d433e867867ea28f433c86246a58d4a1ff433f50fb8bf243ec3d351458112019c0e7913304461bbc3f686f88e2b1c54378514380ce44ca897c439225d450605b809f227f1af43f586b0a27b1d6c34ec0b70d3a1b1a89dc6c1016d448e05b86bd0d821a4434a86a70eaa448c03a5139816e0e8436091378fb61d5289ac1c9045944ce0e78202a2630d4c24c83a4a25f196c32c8520a1d3023c874512da0ee33ca895c41d21cd44a63f6870ea24f013c03c46c98fb61b22892c6c90e2b1f6c36046998d321c52891c00907414486043808918f5447e07380df184d4476141911b80de0b0c10746d38f8e1b4a86ec6650cb202ec86e51198cc217b288bc659067a0b0c191511584c6019c32c80b721ce1b04196869506461bc41598200a227023405550ffa1fe1bb2368c7ed0da1444621a8520a21f1fb435f510d8cb6442e047816ea21302ec151510781d201e2882c1b52199440e07c813aa2031b2c379c7c70de543fe3f586a6a1fb0b0c19550fb8ffe1f3a0fec09103f943e634c86f4a1ef013403c50f590021efe3f987bea1e70b1409d50f18dea02dc34c86c4a1d3196c87441fd84fe08a20fbc1f7003a07f2877c3e700f943b604790e8a1d7073c10050e9820205ca873c28d19ff02dc38687eb0d7933de32d842d085233dc83b8cfea1cb02ec05e832aa1c70744107407d80d601f2870c4850249437e2828528a1bb0d2419350db8c4619f48198646a1b319842f450d780e20d641d750d5803e434e01981f4a1a3141c54350cf8ffa1a943f7c7ef0cbd433632d9037811e05ca192c623206d0c8e19280cb0645432e32c82870bca0334193472b8bb21a22351c6a30e55429e853872c83b7076c0ee8618a19311d4350c7830c961a843f350c782be061a862c6230cfd426684c872ca1870ab4860c7df0e371fcc38d50bf8fbe192a34fc7e10d3e1d1419950bd8d2242ee3b78442a17318ec30d82e30ca542de318839b093542d631d861b05c61952859c1d700691d063528740a16318bc33f50af8d4a1d0419a50ad866a0ae4855c7410e4b1ffc392471d8e3a0cd434f8744a1531ff4853c7ff0e314296156905f8cbe417c38e50a3826a0ae23e9c7d30bf11b6636c87818fc61e02850c6590c6e1a2284fc61b0c72194c84ec33d0bdd426e3cb87a50e691e3e3ff878ea1331ffc3ee46518c36194284bc69f0e520ae284ac49b21271df43c3c7ff0f0d422e8458618a1231b64847c7e30e394236150829901a1422e01780310a8142260f08281044d421e09a849ca10b0bf4339422584fe0892841c27d044d420630385ff0976194283fc44d08e541f600d8031071541ee035907981da01e283bc09308660d8420243c5878a372c1e08dbe878b41ac6e683c51b7941d6003800104c6080c839c28f20e31bb43f5870c8e731fac39c506f8cb241b617d8672a0d70f5c1df8dc0a0d301c41d550678eae41963e386caa0c703140648034a0c3197c3d5905f8fc61fd20ebc1d503ae186282ec07108660eaa82dc5e90be209ec82cc43d01a1415e07f8462a0ab01ac03c505381f2048232bc4bd0cad414630d8656a09f186c31b8654a09b01ac076807aa09711043a890498fd61dba823cc25099a30aa822c65f06661fc43f98742a08713bc1fa85bd099e197c3c790418ffe1fba81fc281045116ce2de83f50b6540f6324855520771f7c3d4c7f30f5140e627783f509a940de32490358cfa40ce3ee90318ffe1ff2817c627095e192a816c10902d940ae30986090b261634142820ea05318a4325502788b6117401a5025860a0bca1efc39b07bd) (ReplayFast.packedGroup 6 0x31fc83b8c5f19191bd63aa8aab0de91d5661d86f5a1b204ac2008b3d231e466c890819d019a032c03186f5192a1de40dc873f0eaa1b1e36380b6993331b42668c688eab1d54135826d19ba317c6734755a33632dc65c8c5f0ea92aae0de850505e22aac64b4c3b8256466c61d8c8e992b458c095918f037e445c20080cd0196317c6664b3d819a032c32d8c9519ee33cc6818b3c992b317c679842319e11bd6200812b019a032c62f8cf50dea33c2200c40121b13236095919b231e31c642e90d1190d318e2d583fc815702ec06080aa987704ac8cd81bb22b11d561358cc288030334060865b0eaa109c210840119f11d560668659019617942b5812b231e466c890819d0182018c32d8c6318763304680826b078602dc36087db0eaa10041d0835319f930ee03180c1019a0674095919b231e448406586590bca15ac63183c918e2111c65e826b187531c632d87730ef21f6c39f87550d8e0e8405b834b06a609ac2028cba98c7318c67281b918e1318e6318c9722c604ac645d1171929318e6318505037a2aaa633c3a118cb47cc3a84c638792033432c80cb0bca15ac0318c650372052c6314c65819a030432d8ce1088e1dcc3ed875507420d2c1a9917698c7458c095918f037e445c6314c5f8cb2478a61dc06322452cf683b8cfa95ff1af405b4aab99c606ec0a58c648deb0f6c22346eda24231ec0e782008d9744b467d46918cf20cbc2668b3c87ef0bc464b412b8256461a100d0f1040504ae09581bb18b606f46328c570c221814170869122e647b435c918f18aa021c13780dd033a033403182010dea1e8436280b707ee454c634420184de0c141004691825606ec62d86b9231e315404381bd18ca09bc62b80dd0c221814170819d019a032c031865b0cb21a44101856b0d96179462f8c730aee319c83b8c69085602dc35e87eb0d622aaa365c6b9231e31540438c5701ba31940ce80630cca0a241a28aff0d9631cc2e88c9e8d73032c06081c9039e08b462e469180c604ac0dd81bd18ca463c62a8c5b18ae0374348826f0dda1fac38686b90526331235cc1bb0256463c62a81bd18ca1bd43d086b915572aac1788c5c9557463c0dd8c55010e315c06e80cb018208a48e3822f23ca30da348c08704de067406680cb0182196c89a86f50f421b1405b82f118ba08b4019840518d2107c635412b81961844302812b0296323464c869106060b846528c8b01aa2aac61d91c705e2323a645c2b504de32940318aab23be1bd43d086ad05e2322c01e8c9d00ea0f6c6514aab856a32941818665068a2a9c8f88aaa994b463c63a46918d22475264fc27100c6037c8eb46cb84c6033406586590bca15ac101907105251a460a591ef193e3264646918f18ea1b2c348826304d23244647829d03f91a468c78c75010e067406680cb0182018c32c8c95067a324406f8691194a17942b582930e221f6c378820322664772348cc91086244543488c8e9933052c8c791db23de326463a51ef837a325a64cc14b23b6327c19686cb192d1bce3f987d10bf11b2e07b8c8d0296032c031865b0cb20c8c15986cb19361334379826304d2324464791c71876327420589f88de7018c07b86cb193610a4043819d23dd1b2e0ce80cd0196030432d9077080a32640198499045a04dc64786cb04d21bcc87551db991a052c095918f0c22181418182b505c2476c8b991f118e947d632c8307139947c615a826f010e47c464c8c9d033a018c07083c3084241228f9c7eb0ede111a8f8c087033a018c32d907719360fdc8f7cc9d01c202dc36087db0de2477a8f6c30523b52a9e32d8659154e0c3c59e51eb80b6047a8f4c29d0689479e3558710a2eb032c06081c9039e45d28f2c03902f20272681c0cd01961964213842b19e6340c8f1c58b0bc932360a58c8c998709cc66151e1865e0a4a89ac0cb018243ac100913518b9477e06580c121d608048eed135191d33de2188cf68e2b1c5410351db8cb619641838af0a3b31f1c39d4c8b991e46e464551d7816e1af43f5870d052547560a58c96998b331415a8c5ea2df196413c916ea21f005405b910f0d25474e1629182a3a303e48e651cf84f617928dcc1d3237104fe036813ea39b01b40dd813c8e9b1f6c3a651cb83a609628e4c0f921e51d6e39f875aa38f02341218228a38b46048e1d0c1055544fe89f80b6a383015c12291bf83a607d2824c0b7088e412435e51bd84f617a28cdc091233546ee07582a2a373024411f822aa36f0a142f551b585860d1288ec1d1223946ce32182ea827701b40dc813aa36319648d850e380de438a8d8c1b504f20c9a8d7c5db21b105be04786650cc6196c13b82a3017603ac0b790cd01f6066a8d6c307066546ae13a822ca35306bc0d6917fa2fe4312397c7f30e5d31c6651814b18e1469e8619180a34b01ac0279078a3470a740fa51a18ef21cfc35d43ab86b20eaa8cfc0eb04920a8a8cec7e10e891a7634e8778a337076413e822ca333044c08b897aa32f09dc10751958c92464e32f87df0fe61fc28c8c01b009a066c0b8518f836e461a8c6d18d18ae055c604518d829e0534606518b8176031c893518980da03e409f51878cc614a28c2c44f096a13b486450e384ee438a8c1c659067a0c8a8c0c6230c9145e6047865b02e605bc3328663005e006c07d81f50492066a3c8c8010fe6)) (q (ReplayFast.packedGroup 6 0x315462b86b918da326421482a3045e0eac62e817304d22cec1118bfb0df61bf419987db0f421d0c37887670fe608241fe87d10c560d541ab85f8875702dc8e982790cb20cf419381bd18aa326462b828906061994331865b0f92065c61b8179128a259c208840f208905ce045865918ba132413485e518d615ac07290f1041102de1d580b702e6306a05bc3ab02561be41d5812b0d8602dc35f919b0cca0d141d5817321d204ac60b8c09181a0cbc8b0812b182a305c332865b0cb219848b580fb18060964866823322e229240db8a510b5216b42618c2a8df305cc60e46c382e6309235fc3ab21d2184430282e10cca02dc1a282e482e705cc634806b0cca198c03c91070176319a0b9c0fb2316433205bc751075602dc0958c1d18d201bc83c40b787561d4403780b7232e00bc866815b10ba05cc00e80bb00f105ce3a8919b075604ac6128c15154e16ac61840b78ea201bc1d580b701da31a403c416f80620e4205bc751075604ac6128aa7186204ac8cd8c150b5610ac13590e91812019460681a3011609dc61390bd016e1afc3f686f90ec205cc0b7822f0446004c0e683fb1822102c8cf8c0282e71b0c3e3873b0d7e1fb4349826b025643a46048065181a068c04582b3011e196c19683110cf230ac0db912f02e645e461180f101f630441a98c07039a011c00a4aa7825630340d1808b04ee466c037808f0cb619645538c3d0ad6179410880cd005e05ca60dc12b18351d461d58751025631c460e4751875643a4308860505c21d44638d07b18d3013c04786650cc6196c8c84c6783364432578c06500ce316a3a8c15b10ba43a4047812b0cb619646098c25181a3024033826f0116068c15a86c1186210ac2d58c1522da46e43e48275045a08bc6088c03005e035c0218677219a0fd40db8af10cf230aa360c08b00ce04ac13d8c27217a107c05b86c10fb61bc43a882090392073c1168c148ea309ec09586590ad6179421d8c2f0ae6308a1d5c75119020eac8cd8c71154e31fc2138c7d18f609ac8908c83190a0f0463a8069034603948244c5f83a207ea0fcc1d103f130ee05d80bf0a411d468b190d9230e0eac13b8659087a2a9c2f2856b0ea2337c6398ce1192e3374672806906a60f04633475187562a9c8cd912103521d4465d8cf9193633bc67e826b00d210841e090488ea30eac553919b2242196413b9187087a17942b581a9187a0bc40768aa7233601bc6478cbd1876330465c80e5078201a41a983a10ea21fac3b784430816340a61ec12b182a42f46138c23185e09ac20f806906a630e61e09138954f10ec62f493b812240fa376c06b00a201ea1d5c3ab22c517f636180b6880301340359106875733dc06080cb033a0eac63e8c8118f2022c033826f080231c464391b90f9208a42158c77187208bc02185fd0cee035c63a45fd8816320a200cc7904de019c640808b033a033406580c10cb21794641856b083e17f43e4822d1872072420045fd9902320c20f80cb019a19642f2856b18f204ac605819d0bfa036c35e8c388bfb09bc03386ec8803036c10043aba1b20eac66f812b183a100467b80bb0196031c06085fd0c1a19846708ce5127608648dc822d194a32a42b1801d081601ec4fd83e30aa2336a49dc3ab19be338420f8cf70196033432c85e50ad632c48ba8067010e067465b8c9704011b2e028907a8d7b013483d43ab8802021c67b80cb01821844302893b196633f4033826f07560b8463482b505e232ec114829d23ea26ea1d5ccf9072a067406680c70376326c36580b70d7a1fac3b78447076a0f341d58ce8927733dc06580bb018e030409586650cc61844302911705c230f43e48229045a0a7400e819712762a9c03c8c12954f0ad462b8c3702f20c14483493b954e057c49d4c3d8c22181488b82e119ee30f417880bb018e04ac87b8c14987b1994331819705e232f46478cab187a31742058179056a24c288bccf70376461a200ccf7019a100486c511588a2410a49dc65912760c1c49650eb81da4346012801d00f119de89f80a0898719dc2614cf7a1b233dc2008663225e14a264dccf901ca326a64bcce101ca325a85ec12b181a03946134d03a1ee30f2040c053010132de65b826b04d232c265bcd03196d41c68d8916f067a0b72639c41d084e317c66e44c9a0e231ca261c4c909864102838c5ab18b9340e1378caa9a0302dc85e86bc8eab018c045913d0ea92a9e8f68aa68f671bcc3d94cfb816e333435f4cf78cc633d621e852899e70d4c6314cf18a0a461a38ac715016d339e13490ea992b13dc820412ba30e04ac32d8659192a1482671c753199b1fb43b04cc5812209d406846cb8cb6108c20f86ca800f018c05b86bd0fd61a9c03a80070401330e14f80d0994b310c3e48cb699470b441954c9f81d6324264ec65b080b024c2024c95887a4362648c06f04ee0342200c60d0c0a19642004c8d879e110262fc28518bd100613d840099170cbc49e4c3b987633bc20f8cf09877109c2108cf8967b10f429047c984ea471a362c0b70d8a1e843e485d68eab107c03183530ea92aae031875587860e821fbc3f7016d1bd60488281045a00cc32d8437080910062c985e487ef1b0435580748257463c20080e11906100406f80dd02563244645840101ba04ac8cd83f7191d1006095918f019a032c32d84010dea) (ReplayFast.packedGroup 6 0x445e8aa86d6a21b464c3235107853a17b2881c1d3044d43fe045808921b943de8c9864aa1e31f8432550dd8a6616d285ec44f09a942260338759226e43e489d800d0405420e045842b0ebd41e600d81f48f670d641f090688afb1ecc2be507180b2444a835d1490ea5417603284990fd6419c09b5059807e037c1ea80749c2f14040cd4d139a2635a406a8e169a27037406b8d12a09b06cc080816a8fa313743e8504781b6011420980a0a07f05ac885810909c140b602c80ac9a07179c3394cfd837204f267cc685064d16062c085870c3133de33785e886cb140c339436386ca0d8c30c4cf3a1fe080a677c35f071533a60928503032d339e00d813c99cb177c3434ce188461d7a66fd05f055d330603681b901a132f619f867299731de42234cb780aa02b2659c01b20a932c613d82a2995714c42ab4ca581d6015c6524ca985fe172412d4ca5849202b264dc1bd18f932661a6839e992f017c1c54c8f827a00c48344c8d89e6197a642c20300260e82641c2630ae2175263ec28720b131de21c83b098eb06e45554c7386b231c621c906884a3104c04f424f84a2093c3394c6da2aa1fba635c35920d131a61ac838a98cf186c3394c638cde17c262ec2630ae2316e839820298af126409b4c5586b20d5a61ec4f7182930de3558074986310ec1ac83ac985f1a6c38c4c2b8ae630a61a683a0984f01348894257850e10ec068425384ae19bc1294c2585fa0652611c685050e0ca2610d0610aad30261308c08983b1e3c2674c178372050260ac65f0e8e0cd21afc35f06ba1862609c1ab0ebd30462128442981b1c9438c4c0b84c208c40e68c09a296088a603c04f20a92bfe07c918b02792aae07c813c8fff1f54359d08f05550b7e359809c85af0b5c30582de8cef021433b420180ce080238ac0670e291d5621387548ff7069c8d447f981c232323fbc423088d1fd613291e08fe7022c63147ed811633ca3f5c42922611f8e2108aaa8fb709a48a247d98256411a3e9c05b03e91f3605e90dc8f970f6483546578c36195a03ac06300e9028604280a0844702241114161810e05821d0c06907410276042809c87f7022c1fd439f80d20e7a1d2c06907490e8e03483a2840b019c102420980ce0822101c0670405081e0338206826f019409b43f981160fe204fc085013d028e04280a287fb022c1fe47c780da449a3e1c7e30fa51e2e3f1878a8e531f8c39447ab8fc61eaa3dbc7f30fb11c0e3f987028f4b1f6c3db475f8fd62bfa347c7eb0d1d1d263f5875e8e8f1d243a347378e921cda391c7490e451c2e3a4870a8dbb1d2436e47978f4a1e5a3c6c7a50f191e0e3d287828edb1e943b646db8f4a1b6a3dec7cd0f851ed63e687b48ed71f343b5475d8f9a1d723d6c7cd0f591a6e3ff869a8f771ffc3de473f8e7e1f2a3dcc73f0f751e8e39f87a28ef31cfc3bc474f8e7e1d3a3d0c7a10f711bae3d086ea88af1f1c22b479f8f8e1e7a372c7c70dc91a4e3f686928e971fb43a5465f8ff6197a3f8c7f90cbd1f663f8865e8faf1fdc32f47d58fea197a2fcc7d90bf11f3e3eb85f88ef71f542fc469b8f9e17e222bc77b08ad005634d80148d2f1a5c00a46938d260052347c68f0029300e13f822c97f7019c6734aa780de465a395c6590e5529260489088928b0244841422581220892058c08d0161158e30e8562841f01bc10743ff81260ffa201c0930805085e0378216842701bc109421180de084210ac06f042908b6048822c844f02441134229812208a2115c09104551a3632c868c8d13196434446878cb21a1a345c6590d15122e30f848a89c7196c27144e58cb61392273c65b09cd138632d84e0875b01c41d6414380da050a03fc06b00fd02be04680ae827b01b409e45618c3a15822b4c61d0ad1159630e85648acf18742b3448f8c3e123a244c61f0911123630f848c80f701ac03d46538c36194a32ac61b0ca91f46047902c82db023c0b6416b811e05aa0b8c08f02e113a632d84e8875f01c41d743b180e20ec203cc3f100f11f2604891aa8ed304ac8ae47678c7219423b0c36120b91d46028904c8e7b04ac615473b825630a2383c12b184d1bf60958c248df704ac61146f982563082378c12b182d1b3e0958c148d8704ac60946c18256303235fc12b18111ae60958c068b5b04ac60544c982563072261c12b185d10460369102881f1f34383419385f609520c8c1930ce206421d9c3b302f205dc6f443b39c2e05f4740428d84ca038c197828c86af01c41d943558f421cf20fec671068101e605b86110c0a01e4874907080f301e433180b704f2196419581bd0a5101e605b86050c2201e416e81b919ed05ce39f876880f30acc05b82790116196419e91d3064e453406080c7017606f40b98079016e09e432c833d064e02ec06381fd21ee02dc13c8659067a0c9c05d8357054507f615981fd016e09e432c833d064e06f409590470cb6288a0fec173016e09e432c833d064e06f405d80c70182474c8a6808b06aa01e68dc87c903fa46ac117801d00f204ac6058c0d208e304460180f7008605e406b809d02c21ac41d5c7eb0d9d0d5605b82790cb20cf419380bb23a6453406083550546031c87b83578cca1984365825a86ab04ac6098c1504d216ac3608c3082e702dc13c8659067a0c9c0de80cd0176474c8a68af10512022c181865b18b6))) (q (q (ReplayFast.packedGroup 6 0x141422586090c26189c25387f10fde1edc3c690310fbe126c33d8647072a15bc2e6858d1129062e44784f5246a0234047815f0cbe1b74446809b1bea062c0a2818891b34914449815f0b6702340478e4d1bf907f643e925703fa16cc92c924524e61c2e32f872324d916ce92288251192024c0488817250220ba0fec87d1192495c0fe85b30e163a3c46c8c6d89ee22d246cc21d0b7e0784636830f02be236492e88cc9d1f08742df808d0052006404884f518da38840be81211d1d20de32f872324f91c2e469887d1192495c0fe85b30126023404784f51186171404d8dfd245e497427288ff247249e22d9c81d102e49ec27987ef0f7620bc10e81e106060c3c41b925d104a113c82185b30a0a173434641fd919221f492b8093012213e476a821d03fa20947cf881683fb08742df84eb03c2197c63683030e1607f49334ed59192495c27c88c3245e3b52940c21d1f3f0fd47cf47cf8f9e1e0c239527f89e643da93ec1eb055549ee2df882ea4f314148a341fd83fa026c144823aa4b3171492c4e4d813622323f8c7e70fe240a491a487da48621ac43e8e4c9e4b39e473281791bc13c8e27c925c9dab024c046808f1bfa3c8c2058f2490fb21ac4649243248a21f40479257101a057c76a813510f1393601480190122023c43a8125022e0ab438c87251c9a21e293ac11724ed21c693a8870a4ef0ab439187e90c9549d62de8884a4e713dc27888ba9d9f023400c8091005607ec12d4e119c1a38441788ecea4e312e4244526f8f5a1c7a91fc2fb011a024414e923ea4db044c156526b88561b12767c08d011e3b3c7085269846a08c47135267902e057c45d52658e360aaa931ce1d04663d5a930c1eb10ad497e29985549cc3383410e8e6091932324175525d8126023c28a84e49cc3030c0608093011e23ac2728515065648e47084e0d81223984706817902fa39da706ce61011a02446ee81771c19496e06180c10126196419580b6a45f48bc41752598b7e230a464c8c924af0bf4674525587ea16ba929c3f5099d49462278474919323240898808919300a400c811f2486024404788c9101e0ab438c87251c9a2082922c093011e13ec9224e49826a3922464c83d119200a400c811f23ba4942464c8e51192203c44782ad0e421e0c27a924d1121239608981171039232646488e509ea493e2798816919300a400c811f2486024404782ad0e321c944648e4d8c6a04d472682b891cb20240148019023e030c015820f248623949274e499c8e374c0bc8e48a4a3490c061802b041e493e048808f055a1c649278e4d026a0ad446e815f1cbd393672682f11c8d493e392915505ea057c46e90a38c6a428a472c0290032047c06180b920aa490c0608093011e13e427284e70a0a112c28a832b21262394156830f0e42394c6918783029e11d2926c44d095211d2849c4f50c6a04d42548115093a424c23a524b8a6608741fa85b4a49311d4923c2ad0e461e12674c08d005200640478ce90321491622c84e6a483006401581f49d9f490415a8e471d9e06046fa5243818200a40a15241811a023c7878e5f030237e2636cc6d05f148fe2e48258a47b16fc10e82f90b6248ee3de87329e231f5c3d685529cc30234048808f1bf63c440c08e60a473225c18788fea46f006401581faa45f057c4754f21a45e3c82708c08d011e37fe7088dfea46318a491b4e11a46239ec0be8e10a12f1cbc3934f15a12e200a6ffcdff1e291a8e35182b8a46f0ae432586a38d461fa291ac5bf112d48ce60682b8a15b18a418290ac9c0f06040bb8e06a32f1f0c4014e67a32e11ca6ffce67030237fa918c17702f2378a70dc17d1c3548be71481791e6548b613e81d9042148ae13b9226a45328244fa836f13c907862df821d0fde455417941df83be078430c522783a20842912c42706a60e9467183fc8d1f019c0e5868ea447022c214875ea44301549104e35880e104c71a522181d6090c056521f8c5619f290ec43b0761486e11f9102a43338c40208ea8a42f13b482247fd8ffa1f7290ad03b0c91484e2998556a423102c2038de4a41f464c81447918f221342906c2e50ca9482e26683f8a413016c092520784f20a8a902c09104fe0342901c05f0069480629e91ff8c8218628fec42f0ade0e828fdc0cf017e084400e807aa3f306cc0808142a3b710cc8ed51f7836a09fc19051f581d602b23a2d08f0e8947ce1879029206619fa8f8c279065547be2988554a3db13fc33951e589fe12228f1c63b0ca504a607d816a824704a400d8122a3c3184c2b051df8a260ffa8eec4bb2321476e1b083aca3af1eac3e051d58b8e17c28e9c5c70ce5471e30d839385fe172433943898712007c1c951b18c1a19ca8d5c05923530d6c1c551978f061fc28c8c4fb08b2122a8c7c5bb21fd45e63bf87a90aa617dc239517788b2123217bc30705ed45d63ef872f226545ce0f182aaa2e30e04247516f86120ae28b5c7d70f7a16d21aec6130ac6158402f835d071545863dd8700a2bb04348acd13322a71cc484782aca29b455489950c9894e43228a5c36b091142f6043808b217a113c3c9878108e94516311864aa27b14ec29c8034a27311642704cc3852e330a89ac7372267021c04482f8a17b13b485e51318bc20342897d19d066944b622884d6a24f04640c551238e1608f2890c4a721ed) (ReplayFast.packedGroup 6 0x6dc09450c789e2431a982c53f00694c0e1a7840707f125160ec8944a603012c1e6855106ed4bfe08090f2a5fb240c0f58912a5f7172415143938a020e4a97cc27704214bd61a684210826011482386770d6a04cc89b839ea5bb01fc03e80bf2593007c83452938b82154a775c6250a623bac3244f0b8aee4a4a243c4871e1601b403592c91a853c2e96e848700da0f0c78552c789da113c2394487a58e121c03592f5028e35aa97bc33d0be14bd60a28486a5e719ec819864aa58f121c0a292c6a53b072c94e52c7a5ba0f0c96352f189be05b2977c1f50acd4bb63bf84729c1306040bb8e08a5d3306c339500ba0160f3c1ea901ca5bb121c97492ed021a4b72976d2e902a2121a975c18125d51a4e04481cf0d254bae06b809ea5d301ac038848700da4b9669f81451acd4b36309848c9b7b0f346de48db87824b92013c5050192031c036806b004e008c32d86bf193a433424c87d911b5403e11b80a0a017402c1ed900ea55f171c44051438e8e0cca80fc21d204940366938e55029639fa7a4c6270c953c3628285269e0f3c1c80683dd201d3c1e1e983d5203d0f1e1de83c9078e405277fc1cf0401121e77f84871e0e0f1c1e4806d1e92052c7864f45a4de1562784c3c707920f0c8114f079dfe121c038806d1e123c1c0a58f44a25309a48a14f09890e0f74038806d1e8e052c78444879dfe4b341da807100d644a46df8dbd0796121c6d9512980d60ed48948dcb076e121c6db512980d60ed41df83b9090e36d2870c7fd2301121e243852c9e8708dc67f4da9864236a2782c65b0a413c0689482ac890f009c00b848707153bfe9668eff1e0a3c047a183b70046005c870806b1b71494603c86fc9e874b3477f8f051e0201ac6e64f0180d60f041dd8f011b693c1677f92cd00e201ac6de8f05079a3c046d94f3f89da4942782ceff00d601c46e04eff80e201b477f83cf077a3c140a58f429dff3bfc9664f3d9e6e0f0c79a4f01890a4aba77fc023002e4384038806d1e020f0c79e8efe9e033c040a58f3ea037406c1ec83db203d406e80d83dd20394b36038806b259a349c75e83db1d7d4b3696683c307923b22966c06b259a34aa973c4df25154b961dd8db4a5c714cc2dd8554a5c314dc2b152df8a62154a2cac71b056116462ca86070b213c660d08f0e9c2b0ef47ec4e039c063c640be8e149c0706040bb8e029e7b052c79e51d38c3a474a96ec07100da3b740a38e7ea5b7188c33d52d984960a8a67dccfb07f1338e67183f8a18b0c1c86252d786a60fe296ad0c30c994b4e6a68d191a0a05e468b4d4da5a6342c0be8d4ca5a706040bb8d08a5a34afc6cd52cf8e3a0ab2966c07100d64b2e69883c11a4d4b26038806d00d635241e08d3ea58f01c40358d6f0782359a962c5c70ac14b0e17d829d06914b06098812d221d4afe1e183cf1fa94af62e58672a577045c23d52b98c76194295bcc2f05554ad693782aaa3cf479c14752b3828a34ea76cced9029605447284ed99cf2051c76c41378412440409b52b19a86051469552af8046005c09252ad8e8e201a955c71b05594aa60a581511cad3c2e1e48f0aa54f15cc68d52a58ce6140c1c552a389fa19ca950c5370b254a7e82a801d041d4a761318200a53706cc09e529989fa066a94bc34d07720e7a94ac1cb252709c410152918a061222947cc370ee5492e026924aa1df014c8774ca38506328a946c0bf017a1a142f2528b86b61012944c0f302fa0582943c63f0d114a1626e9036a507076c1075281834e03dc09b527b80ca06bc624527989be41da933c2690411497602e838d072212141f6524b81d201ea924c2230dfe1cfc2ea523985fe065c70b80fb206d48d621b836907fd48be3eb87bd0b5d46a63de8794a1271eec38c4f9f8226045c4bb4eeb8fbe1ea42a94ed58c6e1942769c5d90c7a1a1a747c6250c8d230e2e088c29cc3013c03e4e4d86e237d423b85f71c93155c710d26f055937d63c28cf38e460aba65bc5330aa523ae2fa924891c3140429448d98c7e0c5c34548c386de167c2a9489b8c46191a445c66f0cda065c442ccb70329220629b856090f3158c2b0805f235121d62e2809b08371f5c3b5841a905f0df41c2803482df006c0b7482186120cd2058c0590161203e6bd8f7f077a3e02406d23f03151fc6679807483fb1e1c24e418b9192490c0fe925703161fc443c880d0caa203c442480d901a02340148019011e12ec0908875022a3922407c0c50186030431c863711021794195888b0b9e0c3c7e947f19192495c92187f1104220bc10e8091026a3baa3f8c8c924861fc40af808f011a37f404d8091118622e410e81351da51fc6464925724861fc4407821d0126023c47588e1248a13e427284e711a614142259092901f00a400c889b09fe048470647f186061fc492b880e9137030c060809105e61cc43c08f9d065618dc92e865511ba12ec466889389ea0454926418ba4ae062c46488891066231c04d8893043a23f2449c08d01223882448c3030e5718f4395488f8b7a492a446c2690ebd21f631b865290d718e4329480f8052006408f8e108fe3030c2d9c02b041d07f643588c903fa495c407815f0b6621aa0fed257101e00a400c8893248a13e40908e60831723249218093011e21f492b81fd246a203c46c888f09ea062c44984f924ba139427388911136)) (q (ReplayFast.packedGroup 6 0x16f453e5405972216fc5325403803a00cc1c55401a1ee17d473351ff8c3a14dc8ff53ff941616744f247e78f061f9a9fec6290c4a2b5a57dc6230c52189457d53fb827a0b5a0ccc08f011a06629fcc7ef0f1e40e29fbc4ef241d4fd61ad83fea7e7188c93b53f1a7e216f42df8a72a7e32a742e28bb8a7df129424753df88964f7a9f6c627095643da9f5c5c718cd4fa6304847d0ca14f9e28392daa7cb082c9f1c5930b1e4f8621d9068a7bf4d1c24653dd83c6453a9edc5370ac92a666518a988f131c6c3c453d986b6100a9ebc49b27ab1e2c3c953d38b8620da493c9970b86249a9e0c1eb27814dc608981c526e14f4613b85eaa79f190429f8618a79b07ac4db53cb821a42929e4c59f139d4f1e0f589aea7831f54157d08f0f560abc9e08556a07740ec32353c589f61164244919106b601741c653798b8e4de29cdc53527351ec63d888e8a78716ec2df8924a7830dac086848ca77f10dc2f7537d89f6116402f805b09194bbe2e392ee86130c2482250f58b9e4df487a921ea77b171c2f453bb8b7a16ec5c653b98b8e45442018437220e4bba9dbc7d5211e0aac15681eb1f3d4ed634f8648a76717a497d85eea42b16ec90a8cb6a76311445e253af8b861eda5f3c44d17cd106620c85e8a75b17242f453ab83d626929d4c4ed09e62e8a9d3d061196d151e2a39040a74b189487b53a3889e399a85fc6f3217d45e61b99178a64f4c9c8a84a89822e4dd2521ca43026a2a229d0c7df022616529cfd24708f54e7697e82aa8eb31e843ac539b87361674255864b0fca1ed42bd5399894a3b52319c6330d354c7629a85cf263946f68de85f0a39f473c2f853978c820b729cac1eb2727470c81453918c961f7c3d4871b11d211c4158538fa48e4c6a9c6c4a521ed4e2e31b8686a45f17349175379a5de4de29c4c637270f12f432853858d0e17342d753678c4a4d9a9c1c5cd051217ba9c0c7d70f7a4df29bfd2e10b2217bc78490e2a6f34de41ff537b8b764dea977c033003e4bba9bcc0cf017e4de29bec5350b9e16ba549ca930b8617045374a93952617145d6537b8b7e16f453551f3844e09d48f9537985464c9a977c36906b64bba9bbcb1309ee2502679c5cd051217aa3d8ccf30f614dd64759276a6e7188c313898aa6e30c24967536f823242929b6c5bd0b762eba9b5c627166d43068608646a6d30d6c83183fea6cf166432453658c7e1a2a9b1c3730b82399a9b0c36108660ffa9afc3e900a60fb29aec62d219d4d6e29985bb245d4d662ce8a28a6af057c4ac47cb8f96192a9aac62d0a0e433a878c7310c4643c28a5c4a522954d4e18292ea915f121c457535186124baa84dd09b05f14d3e0af82f8a69b00bc018822d019e101299cc0cb019a4ce29a5c1b5064d4d26018801f02494d1e08682aca68b045c15650dd8b7643729a1c2ef194d4d0631783090cf94cfe1b48404a66714d431286f32665429e85382f2a67b0c1c8c0933ba1320bca99cc22d00661012942d28510054cde25384b116d14cd6854867ca6671f7c32453318fbe1932997c5370c721632996c71905551f2e2ca87de878b0f143e54fcf8a0e3f3a864c44d21914cae08a9184a653007c0fd5327886e17b2991c2f9214e0aaa3fec7fd0c954c761cd857a8b6f14d42e785b6a6071f0c3e085b4a193046431390c8a5d744bc814529b83e6159a942c7e1230149c63db87df230149a639b82f8a4c70c1c8ab503d8c4640f291cd0910561484e6fa847aa3e70a042f551618c6e1a2a87fc0fb024d42f631190f6a0bb464c326500f8c4e43da668c2e719a13c1e280923890eb13dc43a4eeb8c5e47ca651c5991dd5321e9349262990306bc82e475581c21d5263ec08d18f931fe021900e8d27019c34948db8792236a1e3c3c71e0d094606d82508fef03943fb47f581c61fd23f6c4270fd91fae03487ea98f713fc9384c79883e4c0a611c1b725e123be02092ea91d316ec90948d18372328a45ec1012535220e18490b08fa306f461147cd89da42f237ac0eb0f990326043865b0116320483b8c7f011231ec8cd8c790dea321c30686052645031e32d81710062442c0668405036a02da013c0c700d601c437d865b0192196401385210e791db60db92848e1306dc3e84705810a0224416880b21fe209a380d15107fe11641ad848c847b08f420cc66d0a5108f645e866d0b72021c0458085011214148b088830b8e23bc0f5823d0e0a1c04384908f0f1e1db4269841911d20dac1b988d108b24c728b0c5c922c14c9621e828101a145862e385b9010a022442a883922c221540f58838a64715dc2cb8858a64310e43d948838b92220a98fc1eb04794c76246810d0561448e25c85249183074410748bd8b8e230445e50ffa1fe07ac89187c4918317242dc8085011221bc0f588c122c308f48b090fea637045c926531989724c5e22c91e4a62b0c5c943531384ee085296cc02f003607ea747c27701d64b623f3c7e71d1d4c4630b82dca4cf073c933530f80b6049a70dc4ed1c353c767f48ff30b563e8270dc4f509e6259a704ce091c363c72986c4ff09152ffe31886270c5a2ffa88ac5072229406e1e1900a9e13190429b858c878b3c241e247cb9e1237343e58dce9e133c2480d530b86e60dc44f1528582124a1263ec06b01d231f2613c0e9184d414e0279052a61313e422c84e2a60f) (q (ReplayFast.packedGroup 6 0x8a2977d2ef07fd46ae06791aaa983087417954bf8b8e4abc86992e0a96f014c03e54a59f5638a411b8f58a213032c8845423a54a481a97bd3bf196147062e38562a35702fc1515165831a171c30e82fd0a024a140cb819b22ca459c8f44251808a09428b2c61d05fa19cc30680270ace0bf40cb819b29261f4a0eac61503aa508a895c1b5206d447e10e9322a0f300bc83c4ee180be1582013c027032e066c047949301f6459c02e80b71adb0d6c01a4d2d880614e41ad85668d271a4c7428d2d0296396237ac29d04b91a4e3498d4502a23b82349c145028e35b2124c2eb2585063612482fd2496171c30e818d0a0619cc306865b0d26159c02c93b9016e1bd419e9119a2ca1bc2387c4850a591bd696186f501591a4e124861d0b8e0bf40c685030ce61a4c88c86f50e1d4466124833d23a91c3e02b92c301591a4e30e85c705fa140c339865b277202da0c6c5c7031a501c02c8291871614e42b1418d84920bf4196924b0b8e187402b91c10a024a1434986c118361b3c9578291011206342d6819f05d6482401780f903ea1afc117829d00ca1bc41a28261223e4464189912a8d2746ac17e85c70c3a19cc60d92f7016d0a468e0805705fa0cb42e3861d0ce6196c37c8c1b0d9e1ae402494a503ea08bc14e93b90de202dc37e8261223a0d3c3618195223e441414880f10d261c3aa52c2fd032a524e019802f0cb640dc88280cd2763327405b4cfd85ba33f416c51f58c1e19ca5f3c61309cd132e39786f309960bd2127c28304210926124824f0b8e2f9c02b81f50a7615828b7c2870bc930066008a9e96030c145805063860e0cd279ecf3d1ac5092612792af0b8e187417f91f50a024a14306865b0ace100c12494a50bd936fe1dd8dbe97cf093ca03416789fa11840b391df09fa524c27183ff02ce418a5e7d3b117ce2f3a606c2ab181a45ba8fac5c70a72093c2b051af82ca138a351c6230d464512127c059011a171c30e91f525c21404a5b82ff014e07c4124824f297e17ac01391af06fe177401a80d10236058aa5fd1ab0c3a0bfc127907d016e4414a1550a7843a429aa5ec60927c552ee32094a90c312ab61838aaca9732e542de8bdea96f17c48de91baa1b70c1c86d54b5861e0c1c4dd54b385ba52c60828618a95f28449638a26a54b02f405d83269803087460051f580b24a948fa91d4a95b0f041ed8d9aa9572bec87b54a9854a52a2a52d0cb0ce54efe05e80bf0bc94a969528249294a4efc9fa54a9854e00d2a52d2a504920bfc2e3861d294921162438844a94f0a1410854a5a50a17ac865d0cb016d40d631190349e533ea480482f11e514bce31192f2955b0c3c55652a580b24a920b1c16303294a9617f85c70c3a158c306853925492cb65918b2ca947114428390b6a9433ce46d1814b1de9527e2819027006a046c245549d8c2e0b62a4dc30705e5526602e8124a92f14046335495854e0b62a49c4fd09c1429e1558307214d42a685493408e3b1c74155535589de4d52a48c62717413c1e06880a71e0d523e3138a1ca7f70bbc9fd4bf38c4a2fca93fc4a724fd4a162808672966b4a1496d4b2d966a2cb2591c4b51645523622f83fea91312d4a444b23895e2c8a5e2cbc5096612a45b54b3589522cd28a5c6292295522e25a84af14e952262578bc2a66f4cdc5ae84ab17852c1658284ab16454f5622586f2978b2f142568b5ea10f18d422883f509de141c84393d5099d521e5838135154152161f6935f20a9520e5a784ef16e52ad69ca8ab4918714cc461548183d647128efd1df09cd51fe29985aea10f141c8434ac589da13cc562547d89da13cc5d3547b952642f2a3cc50511c151de27790f6a10f1144843469f8d3e40a2a31c37328c551d61728652a8e707ac4d55471a3421112a37c4bd0a5951b631d9386a83b50743f7546ba55a19f2a34cccd0ee1519e31c9386a8cb519427684ef172551965e784f31751518e1b88b50a8c3146434653b1889e4ec2352c5050d49517e281848aa35346a481c5459a8b2483aa2ec1eb0f61516e8468348a8b312949e5848aa8af11444d653f989de4fe22aad2b50aa94c1629e9304a8ab1de437447fd8c461ff20fec1fd0fb9452e0f585c3256e112c0f5862905561c7c39187ad0fd2155c8a5864aa8a74ad44744a9b8b8616ec54d5451a3524372541ca8315264482a27c59921f647baa26d1a10881512e0738442a72317642f450bf8e921ac2236c629217d11ae9c8846b08da1ec253ec5c30b7629f260ed41d0e311e2660e87a6893b0ab43c4849c8f2318b422885070f2219faa24c2e510f9511e0f589b8a88b056c0ca54438c5a19ea854d0a90555510629985b0a87f4f7c379543d83d6497e95a925ea8770a0485054398e8a0ab2a1bd1a90b5d50d62cd91ee802b1e8c00a5433822e4292549d37b15252efe56a8135177d50c62f8942f8d960faaa16c36306ad50ae0ca8197285301540925427850a4a0aa12c117273d508e2b0942180be07d281ad0350c95507e21a9150a83b1e3c268541b905e1582869c05f21a60e2aa0cc02f0066118a9c7c117271d505e0e885928cf71edc400867aa82b10d41ff53858a0a4e12a09c5df0bd15046142820ea81f12d454451218c4e4482a06c5c725c1502e2828ed2a8130daca03c5c70ad12906a0385c50b7a2902a03cacb0b7e28faa02d4050b8a) (ReplayFast.packedGroup 6 0x604ab688bd16a6349c69583c11a6107060c086b90a5a14a4990817902ea035c042867320da1504ab681b7117a442c26084df038255ac5a9833f0672349c6958d291a3e348c034842106a6102c1328cfa8ab70f0c72a4541830205e4530956b055a0cfc38c915505f208cc69c41839d2a060427f852d090a1ae423e84bb097214a4990861f2ad2060c339906d0a82060435c8175036e22f4885816b15f2137c00d8031020e0e342ad8e471a4e34ac68a8d291486102c8ff8ba107362ed2723c18116a74aa41e18755829639522adca6301362d4a2a0c18102f2035c04a8085065a39ac7378e6500d2108419f83391cc637fc13281a30bfa4764a8f8310830755a427f852d090a11f42948181030605e40ba8e95012a187c9c68af90a3255bcab581c10d724c847358e6f1a2e391c8e68e4f005e00c408183170c7e0b1c30c933f1bfe397c2ad85411cda09bc2b58754a71b523c2dc84ff271a14b2ab9c16b2ae3006cab3556f8a362be4885556d9cd639bc1e18d16aad7358c45e8e64aad33a540c084ff0a5a121435c84a50a5214140c1861f217a16e433992f30b9a33da69cce63117a34e2727c1bb028134e67278d391a3d391e723814b1a2d3a5627f80530a5a12e403e4a439486026c567813517413a4e74a840b1d25559e018838caacb05146f05563882623bc980874f8e9e1aeaab0c05103f607d42e58560aabf076413e820eaabb03e48c58142aab7230402880bd20a955660278124aaaf10cc1b08356aaab42241d09553801e55460098200aa9f0efc220554d86b65052aa5c06500ce0aea0c9c5c9032555266318344aa8f13e428a84e2aa8b0a1410a52ab822e4aaaaa1c5130a4915568a785f30aa9550608c84f526e9479e06f91e700e954fe2ec858caa7b107c221553b8a6e503495790d52a73017c9f1820b03e9448e27f9122aa6f043498655358c26138c27383692829465e8cb867e8f3714340b086d10f3554ce0f482aaaa6319c4294552f89ee49c28f4c2fb23d154b627b905ca883129ca209144981b18bc6064f158c5e3c548584bb797fa17045db43f780c60fdaa95c091011a094c41d5529880e4c0294bc421092a4a5aa93c42706a60e7a62bc0f3033e0582237c1af18ad0ee61a683b908de0dd2727c1510296393a8bed17d0e85549618b82eaa0df172483755238c4e49daa90c5cb1101547e15982eaaa3b0c1417a551b86064feaa8cc3030ff907f60fe8f48877b0ef480955178a064212a8ac4f508f554060a283349adf051c0a28d6ea8ff1c6c34d87b709d64f7a883c5c9220d51063ef877f20fd50e632094e70c2a0b829f6d2cd0acd4bd62e392c187022202935c281196f077c1164c7f8b16529a63ec5bb28fd2bf62dd944095eb19648e94aef8b7632da56cc1bd18f92aee06c8c7e83e3172c0f84a41a0ee02da49cc06525e91e4e03292c08537022c935429585360a54068477d89de1f52268caf915de1df457e943915b213fc294852d15ca141425284b915762bd426884ef159513463c9845109a2057c49c950105fe29049f655018c3e1964a8a867295eb189c3f08af50c8d50e657c8aef2a2e2b9257cc4f928711df657c84a5097a12ec55d8ad915ca1134a8c852911c2458427c950112720c0c577877d02be455417a551995f212ec56c8ae50a2a2bbca8bc4ed271d54562dc87d48243017483e812095f314b429584eb09f213fc280850515de2b6449c8ae508a212a408a84750efa1e3c57c55138a7a41a2863c1c5218d544631b8687050e4582a87d07d2931543629384ff0a02048a57cc15f09a12bd62cf859d15ea2be4a85c5c72721542608c82acaa0f4234a2d95058cde17b2a81c05d07155406275847306da2b2aa7fc51b0a51424684882aca25f44bc32454fd822649da898c5df226153ee2ef80d0a9f3146467250c789e2113c08a84750db2431a18cc31b06320342a1cc5150a51473ea1c90629de7473c2f44da19d4a36840a38ef2a9ef016402e81909b7f023c04984e6878f0f1c6db8dbf1b9d042e304860b021553d607480ac9db314e41bf8560964b3b6458b84f3164922ee27684f311750a461488568a74713b49d154f39616173c5864d3982a2051469c54f18c2a181c16d54ef895e12dc45454ed8b121862a75c2fd1c2d53a60de8326a9cf19042c954e388b2117481b52e9880602da0f8c53b03e2158a8b2d19b0b1e06362ee822c804f4594177802705fe06342e3861d0a02538c0f9807d25d12d16153903696032c045a254e5a2a202daa71c5c729be2ffe29d91c097e72ffc5f954df84b6097414b822ca9ab14042965335860e4cd415553798a0245ea959d1df261108e610e8238960b2c1425384b1160d434e7ae8e31046a3e8276cc4ed09de2c4a013c5c729be4b84957805f0a6e18742809165031a4de486981f506fe074401393e30c12190417394d509ce063c8fc807d1ac73b646b192b31a4153568b294df255e171c30e818d0a02535401354e18c46470c32554d599ee176ca6a4027804e4a12a6fd16529bb171c2f492f70be1536e84985b0a9a345143f487470fbe1cbc38d94d0a9b3056ca6554d58b8e17c488494d4a9af141498454d58a4214a2a69c2310665534618394cf86660aac11882f2a99b08641794d6d812635b2a65c30705e95326028807ca98f02e406182a2a98b167451a54c384ea))))) (q (q (q (ReplayFast.packedGroup 6 0xcac3b290b9064d1d9604988ed11fa238c24c8dc7071f0fd4463417f812e211c049808f09f2139c30486130b2634443298866813315ac1c88093011a00b400c809902fe341c6a08221098249143b18d3d28e20e3a3b1c353084e0eec2068ce3074108864238d5882ff025c42380c50182024c014808f0286148416884f917ce539a04cc099018200a409e40998ad60e44049808d005a00640478d331a0e351c6a084cd085a06ac1a9809907f21d8c3b291370da60e941d0928909220ed41dd8d151a8a34f4242838e8133024c6a0808d1a0e102c6a14097908e0e44048808f10ce05fc92182210132025c69982f11a6d1fae03480db18711e4e89b83a0813308846ac92450f2602440498d91011a3434016801928ce0e3c04c8d8c8f2735649228093011a00b400c808f05e234246ad9467071e355c04cc8db0131025e1108091011e025c6af82f11b25025e0498091011e025c6ad82f11b21025e2b5808d011e1e4c04b82f11a111e4e3f587570f3e419424c842d035a02440478d51099a4a041878510812f15ac3f59137085a06b40348083011e09ac04b913b01b63572110c0931b5602346878639005a0064a338c57071e236c6d38099881a229204bc1a701ee0d4c2138499099a32043f592250ea61b44666816107f2087c110809701321e4a0bfd0b902fe21a42a7c307108505fe00c802b03f6023c048808d1a1e35546c58d71046a030c05c808d0122215c421883b2a56153c14492fb208a096c0bf82ff1011211e395884710fa23f404980911b1236742ec85ab1b492326430821d2a55211e2ec80c30056446c2c84391908e23241c888fc9ab3031406085209a23030c06090fc8723024c6dd88f328e2231c1c888b106de36ca464c6390ca6023c6ac808d1a22030c05c8019012200ac46490b903f635d46c7825325f6096c6b382ff02f220226c7c08d1a2202446c782351075232646480911b1e023c6ac80c301820bc46d4484790b6215c2cd9471108d0e460168019118e0e441fa949da48a23b2a38c02d00320fb472f83eaa8d7370c2b88d80a78b02446c780931b76370c2d588fd265e23d2154c03300620aa29d3c5c918cd4e36281933f85fa2bd2989c5bd09ee1eda710ce2115dd40ee81d8aeea5cf1964339529b8b960e1c94d52cb860e51ac831525386e62bba8ecc5c10aa9456e0e582aaa25f18a48a750fba3264d9a734c5c31cd1425687d8552a0e7098c10150218a623c4280ccb5f0232257a80bc5bb274d3e6e314912e9f33045c4be4199821a19a4335861f033223927cbc5dd0bd50ee602483b89e2f19041704f13843a0be275ed545262617aa74ac0a704b93a4e27a90a486cb187c17f83649d0b0c7c09e436786ce136c2024e7185b20b740dc94b3027939a60f585549ccb0e547074e638b96158a72fc39109720e3272bc66d0cde065a72ac61f0cb613ec3394e4f8cda19c412c4e47809a53d23c4c4ed089e14cc1b9929307ea1e22709c05d0911383e83f844d2129371618782f28dc3114492945b39b8a16cc3704e01846e03648394dfd81f603fc2714df98a0612326e2c1810dc136b60c081771bf12fc67e385731ef92f6e5f884a917b5354e304949c9a7f035403a4d39850208b268fc3190d1533ee1b7929290434ab44104c578976194261bcbb51f32405c2bb9020976b2ed47cb856f1f352ed62b9857120312e865d0817d02ee384a5d0ce0103023c5a374c6e91bcd1b9e3738dda96a7007c03d47139bda39c40bc8e848e1f39a40bc8e7c8dd339fc0bc8e6a8dcf397c0bc8e748dc3383c0bb8dfc8b6705f4789443f8b6603421f9c1c70dca1c4a0c1c4ff0e1e060a164c21504220b240ed421b85fa065a0fec1df044d060e27f852d03fa054c06b8e9503060254a758041065a051410d843f010a156c99086e9117a393c8e6802f16a6067c0e386e10dce1b7c368914906aa315c04f809d098208bc2e28a4307e6367c2058d9c87e713bc1598085058a0b1c5da8dc51b5a0fcc5d04bb5810a102c6dd8dab08422e861788ba10ebe0c4485e88309743097c13782271af12d4e6ac8d531aba01a421082c5058e35546a781a304de456a374c0d7065a350c69f84210dd2067c6998b531a82102ca3888ee96a710d497346e98082035c0e386e10da2452404f840b1a8210d494584c109be4a24699455b89fe14a221fc4ff097642d42938e4f02a6351210dc15103fb035c74a8183065a13fc294852d097212ec99081fd0dd200e42ad81c70dc2452404f85290a5a4c8404a94eb0072156c06b832d038e1b848a4809d043610fc75e8399121d156e0cf81a12ada22f42ad8e56843708bc03185290a5a4c8406b8085065a071c37086df0da21d7c12f8b53117a4734ab6802f01e2089c0b0821b1d26130452146e989fe3a540c1852d097212ec0fe85291a564c8496541fd8a5214b499084a50a0a0254a7580d7065a25544af81fd1a56349c2108ba11a2a06840e38cb90dd12e869908d270842035c45e91cd1a2e03c40cf81c70dc21ba4368877902c21104260840b1a52290e21a928a83fb035c01c814b03fa071c61b86e283fb189c0d187fd12c22be44ab845103f915060a58e5a818f031c2d64339a78a139a0e0c6290c4e2aca0c1ce9509fe187c29684b9097612140c181c106721724530809b16a10ce674a84ff0a5a14a4990848502f2) (ReplayFast.packedGroup 6 0x1fa430c05d01f2049242bc4f509ee2e3a429c5bd27f120962998629256d2076313927e9013184c304953e8fd704647494713a052426481243b39c121c4a010c08d0052006404783b309d600843f588090322205e4218124901349cc41284ef102d1fae046808f248a08840c887eb09ea31b23f5d24f103900861d980210fd6043411094ef101213bca9188dc9013548c45c47eb811a023c0c88809011a023c0c8864324e6491447294ef097e1c4a1d9c01901720ecc04780290fd605d408f8851011a044c38984b900f6030409e8d63214a0084321867b247e0bba428c4a5107713fc29647eb811a023c40481910fd6043441d4843897214b241dc67b21490ece41d8021003200a4092808d011e06444728843076612d440e4843896a234a1d9c3b31c1a16a485243b38126023404783b31cd920ee046808f003200a4092819111ca20ec46988b5107b16f4852483ba6ea0082419c38123c231ea410c50125cd1f4e27f84b922e11ee6046809119511d9625c930c8cf7496443843919176233427788b4858b20844414221a48a00a400c812481330fd42de9437099d008601080c5005a0264834946706ad02660108221013222241c8867b1146231c16288fd0b7a08743b288ed07ea1ee476993910a0a171c47186e128a223ca3dcc8a301860304049809112020c9c1838fa28ecb024c0478f2309f2139448088e30a0a0c1c9ae467b9112231c04888fd011a023c92b88330136062c10e93151bf624040af867b11d90e4646382c5072119ee46392571066026c162839501260234048808f248a13e427288d511c61414316821d1c4a388c20384a91c1d0b1627984ef05890e4611085d90b9a231c47e89010b7a238c3168391222a23b21c8c093011e13e427285050cf50266463822111fa16f4049808f247e17249c88901275a173404c924509f2139446a88e30a0a13cca2140999202228c2de88ed09de0c1c04c422180420314016835683c308741c8417f8c1618542c6415d8072169469f812b8f721aba04cc08d012241143ff828903c6094a04bc635026a48ca041c3c92015008601088670256186c04b80990c7605fc8f182c303c20c0c42182b30126023404180290032023c11082ff1012047c0e281130dd2383472e8dd71d0239d4213815d01aa15cc1348714844319bc06180b9003200ac151883b03ea1d9462b93870521078618180c3018202e400c802b064e078433692fb044220ec0fa8af50ecb4984155871922aa0cc646482f28443023400c80910056172c0fd825283c3210c04680910ce6078412d8e4f03c60a241558ce90e3620243a181c50661078633984eb10760784430417f812e026431d8029003205fc62b812482ff210c046808f02fe0644404417f8122023c0e281131cba39dc1788e7a8133026404b82e48133025c43e86530eca0304062852101860ca4421883d10d2214c42883051f9d025e85c880c8043025c010809910ce171c0148019217218ec0bf86510442023401480190056023c0c887eb0fa6049424285689053102c680471d8ae6370a110c11f0e3a20a4450811304411c7600c8029023e00ac06182110e3a20223f5c2ff19d11c76046808f1a9a4a9c374443f82fa382a04cc097003200aca0681f5012e0084784853729ce02640bf8867281a091c957853729ce19042b580c501260234041802d00520064048808f0ca60b0c15f93b123fe4fa4674812511ca348c6828d1d1a4e34a468b8d2b035209ac21383530fd502660bf86410186030404680290122023c2e392af281a17640f19241247e0964193866505fe10fc32991eb057e47fc9f48098887f030c0608327011a24044518833060e498c68781790e3902664728d231a3a0bc468b4021812e225404c925b0c3a031406180c1004202e421f92a10c7218f447e88c710ae171c406940d0b7a043415182470ce613ac8524221838a346204cc80d012e05fc06280c3112e51d431b80990bca08849e2489785ce030c06083210056085c44c88a311ee0c145f846e99c061ba244ad1d5012d088606180c50bca00ac10b946b0ae6088242dc0c30182062c19048579132030c060808d011e0cac92181911c2220ca423cdd90aa237923b2c093011e18242a7c4f909cd025e0bf80968723173c7d342c5a93a23520bfc0b90032415204bc54f108e025c1c8885b10ce15bc2b980c3012200ac047887d042235e46a78d870eca19d416286851a6a05fc6c2454f812e216c4238097072215cc43380c3018200ac85c8327042221a42a78d7c908f025c1c8884710ae088606180c50bca030c01582170126360c0488220908f030c01582170126024442388571b0608861108d870ade23d2423c84710af15cc42d484780520304061802b042e211c0a18d34908f030c0158217011e353c0488d790cea05fc6c286850ecb0bc46be417f811e353c0d380931b060d4c213802d0032126426685110f3a44dc1cf83b507760e346bf4099818600ac10b80c10052026431b88f70286238c2b9856f1a6a361c24c86811b090266061802b042e03041958099112e23d447f8573061e35f204cd243018600ac10b80c50122179404c817f044215cc44a830f11f108866bc85ab1b0d05fe6c585ab1b610266061802b042e024c6d58d411b062ed415a8894812f05fc1108099012e211c1c880c30182)) (q (ReplayFast.packedGroup 6 0x39426d8ddb04c6377c6ba83b50f4935d66eb814b10ce34126b8c4db1a12376a6aecdeb1bae108407284db1bb609bc684800c9a0f05346eb4847817601fa3cfc26f1bc606e439c47578f663792001c27100051ce63ab8dd28baf555c6f445a18cda17c226dc4db0196175c6f044db8f3e211c6f980bb1be2136c6f3856f0b41136e6ae88471ba601940658d0704220ddc32085851bbe37846f982671bae038c159819d186a30cc16182bf1bc6186419787f50e1a1ce484183111bd219e46f784db20ed31fe6688de28f3f211c6f9879f1a09211e6e980bb019635c41088c7f0ad6379c6aa85a19be2415403f805100a60ed46f28847069a37ac21085a09ae302ec00e90551bae356c6824d67819a02ec1f28d5fa59201ea6aec0bb01964a7a6aac7571a0935466f681571bad344627f848c8f3f37c46f08c8301961e7c6ed87571ba6175e16385d6990710946f5479f84e206746eb80dd00060f6c6f547578296375a39fc2b3041d095e038802101a2481412f828304f237746ed8ddf039e095c10186f70e7e320c2d581d9a6c237a2012c1d91bba00cc015802504da37cc3ab8c9b1bde12646f3858b11c91d5e1308d511bbd1d4e21a8dee86ef03b482a8dd31bae343c6f8801f006e014402988471bca37c46f583cd01da01fc2ea83e51bce10841a68d110ea61d5c3a5879f06ee23fca0a84031bde130424c850c8baf083c017813e84af00842b985711bce095c6f941378ad604dc6f545d59bae08260a68dec826f09f46ee808904ee377c1428df300ca097c06780cb01ce1094363873f0baa175c2d586750cf237a46f7852109be00461788dd4801b06b403282b5001644ec892915f00220822005c00b001a04da687c1a10346374c1688de28d4f02242c58de700d2034c05f80bb017a02e43538d051a5637ac6eb8ddf084209841188d0f19fd1a9e2c58de71be2034c01e83c900ea1a9c6f58d55084210946f3858b1be535566eb80d30176022461a8c331aaa09ac1368de31be6160c2c48d591ab7052c6e94d5985a2050c6abc10329613556031814b0ebe374c0cf81a31baa378c16891f89aa3375c076814b1a09353e1448d4301dd353621190489a8f153c2904d459bc244746ec4d4381da0f9469bc5f10cda14b2699c0211be134ae03580ed01a1348e26f90ec9a3b068c132875e9a330224135913a9a2f0d7c9014d11874247f42b585731be6376c86894a69a1f06840cf8dd3117a3752686c3b71bca014c1da807c9a1315cc6f84d0783a2376486881dd83ba07646ee81e3017e03b46ef82530462341c1f18df10aca211c4d84d07806641a2070c0e100e916862d083a099db039c2234ceb84620a3a3acc2c71bc116863ac85a099c709b49244367886a0d9a668c2c31bc102061a9834f1bce37941f180809973022477f4ca99bc61fd46eb4c6d81c606943f84c39884237aa26cc0e31bad0b4e1698ddd22521bdc39f85d50b5649e46f442d3887206f40358c35186609fc902876d1bae06846e990ed209a47e426c82d3187207f262ec1a51bad23ce0cf8dd68fe315c43f88089001a377462e827f045e08a23f8c26300ce080467f81c9039e08bc1128ddc800715c44798003001a1fc2632c7611bd131866f881f98ade0f04073842103f231941d047a598ca0e8a0fcc0e7078210840fc8773088d07e61a68de50026002413380e718c20a3c117856f07821aac8af87a500ea080c2d08d051bb6150c02981f91bb208c44a28ddc98c30f04073842119721c5a61fc42f246a37ca1f9d15305e90a36146832f03460fca61cc2ff014e066a60fc96917462e348638b188b6716cc7924c19860e284257bcaf7060a2cfa580c307061e2aa2556caad1601248608981171241302e27e91ae97cf114404c4bb5a4223ae247fc8ff1d8210346f548ff8826101c6f448f9865e3d52469c8d31ea209947a948d384c209ac7ab48c981c24a3c4bc48b981c6302a06ac61b053a0bbc64980d5053a234c45c88f9053a0354335829f052e1724464801d009a084412d818d0bd123e602888f8919b10ec46648f98c3a317a466cc7f0b1600cc1ab48b9919a22e433491cd0a5123d621083bf088d233630d829d05de233246ac01f0759233606a88b90bf6180c30f829d05ba235463081452ab2313206ac61b053a0bbc06a48bb803a444a06ac0d51172187c14e942911fe324a06ac8bb119a00f430f829d045e2ed406a8d3f0d52452404e8175024623e447a4bb58c360bbc61f412780aa049a5c7c40712f216ac1fdc771199a0fea480c61b2685233614e8901119925e6203953c920322e414e861b2686187c0a8920911e9233630d88cc91ff054447a48f384e2001a45cc61b053a0bbc47988b901f231840a58c92917323cc14e861b117123e614e861b05de054464948f78c36334247ac61b05de3132479c01b053e0a7446448e588760d5a46ec4a716c9235630d82e71831232682a88d29177232445d83b50c3a187c1c48cea9193186c14e82ef11920f5466a48c9853a2324469c61b05de3062466c2ef192523261da886691770ed445d83cd079e219c61648bb876a187430f8389076a33b41ed8867183d22e61778c9302a2313245ac11712f1228e0db84d9221522860ea81f6913306441804897820e05aa44ac5c1169122262e08a5290e317043db486987860edc6dc486781da) (ReplayFast.packedGroup 6 0x379c0118029000e107421680d1251a37ba353c27f1bce30e46ef85a91bc613640098df30022374c0d3808704fe379c10b80f1004600a489284991bde4a3464d45a991a2040600981011be5004e6a2827f1bce10bc16a8ddb0aee00446e981a7010e019410b8c490d8e43e43ad85a91e16004c09a83a48b5309fc6f3842f0022374c0d38217010e0b546ed85770e290b5601782d50506334410743fd8d0a30ea16acde305e20a6e8cd8ddc852702fc834427f8022374c00d82931a0a09fc03e429380221ce213fc3e50ba9095e880926683574494159821282030a1c6f182810eb100460d582571be60a046ee82871bc604040084257820237540d582571bbe09e46f182750eb1095e12b8ddb1bc20b1c35342579906019c26c8293035604046ea8087042e312434c90f91952033c05e827f1bba073c78582571bcd0a4e08088f31ba9095e00382571be106ae6eb82931be6320c0808dd5033e06ac0148023000e0ff406880d305aa376c10b802f197231fa0d5c29b1bce06ac6f4856b2aad15e6260840485370a4c6f980290046001c1fe80d101a630ac6f182d51bb604046ea82170aee10bc2bc41ab852637cc0148023000e0ff406880d31856378c16a8ddb0202375410b842b0356379c2bb8578835706ac33a82931be600a4011800707fa034406982d51bb6019c0808dd5042e00c41ab856b11e60a6a0d5c5a91bce0a4c6f9842b07e200a4011800707fa03440698c2b1bc60b546ed81011baa041410b803106ae15ac0d58d471bdd16a61498df305aa376c2bb85a885270a4c1fe8c2b1bc604140818031186a30cc8b7856b0b02379c2d483ff1bd116a60148023000e0ff406880d31856378c16a8ddb0202375410b84270af323cc04387150566305a0d5c08703561c5426dc2b306550a4e0148023000e0ff406880d31856378c16a8ddb00ce04046ea8087042e00c401786851bde06ac1ff8de90852488c624870d21f208b46ee8bfb05660c84196908d0526377a1fec4db1bba04046ea810507fa379c21c8433087637bc2748de91be613342d58a2287fb37ac16a8ddb1a8a136c6ee81cf083a019c0808dd5010e085c07886f71be610f421b8def1bd206ac2668c8106a617f489d86c704021b4c89b81730aea15e40b0952707fa0fe424b85a919291bde0e7841d0202375410b801b1e1615dc37b8cb90eb606ac3f18def06a610d46f447e3883a02fc1d087e31a0a0ed403d4d4d880a37a26a2c5d71bd531fe1168ddc985704046ea88d1805e08b43acc2f11bb90b563ac82d48d4f001c0a042d5805e083a10bcd4d04be00bc1078d4d042e37cc1398c7e842f353412f80f1005e1a9c21d843d086e37ac6f38def1bd2234410b82b319020b546e9849908de419ca9342d5805e353412f88d1042e30d4619810505aa0b446f1926b185532061e18d0d1a09234635385e30ad610dc6f4843d1bde10ec6f38d4d04be03c40178007045a37741358de3065623441598c811ba51a9e6a6825f004600a4017800701a208b46ee826b1bc608443538d449ab708446a8c58329d935366ed82691bba097c26dc02f04590fee2128de911fe136c2d5834f07f534ce0d28d4c9a0f34ac6aa4c658342375a615c26b1bb9211e6f388470ade37c2423cde7069a10841da87a5874244dc3b987f68f3f37946f3834d084201a404983b50bae001c21a879f1be6375c1f5806b01da34ac6488cc504f2376c6ee8de30aee068c3c98d188f3f10d4003827b0eaf34ac1f544db8bae0fde6f488ff2a7909be21d800704f634cc695420984c6038c0e582030dde43e43a582091bde108c93d808b18c9082621d8761264241a46f48de5069654a46f841d9850e01ac00380ed067a34cca7d83288167001c12f82671a56377a006c8671bbd001e0068d05000e0ed43d28de7019a02ec6af400d800e37ac3d28de7019a0f641e787571bd9001e6f580070f4a379c20f81d8800f37ac2eb83f71bae001c68280b31bc606e46e9800d1bd6175c3d28de709b6376c0ce80bb029a37b41f286ed10ce376494e8dde816737ac2eb83f7000e34140068dd709b6376c033819d04de02cc6e981bb1a9a37ba059c7a51bce359c104400d9bd6175c3d28de709b6376c066808b010e02cc6f48dd506c206cc0da81b71ba6378c6f7800d092641a41f28dec800f375c00380871baa06cc6ad40079bd6175c1fb84db1bb606743cf80068baf03946eb43f78ad61e946f383f71a0a211c1f18df11bca175c3d28de72aae37ac26d8ddb00ce06740658de911fe0d3c22087730ede1d343af952904d2098c6ec8ddd2436377a423c7a51bce03341d843f78ad61e946f38deb09b6376c033819d019a211c1fb83ad23b60d646f4808b24223402423c4db0f3e376a1fbc56b1aa21e946f3819d07c2379401f83f70baf022c2eb47a59bd6136c6ed8067033a1e946e981b9036606ec6f18dd51bde375c137808701ca211c68283c31a99211e4238deb0f4a374c0d98dd5010e067426d8ddb00ce375c07281b91bc609bc0dd8def076a35323d2cdeb0842136c6ed8067033a341c6f68dd701ca1e9424c8def037a06dc6f18dd504de021c89d91370296341442383b507ce37c46158de48f4b37ac6eb80e50842136c6ed8067033a02ec0a58d051aba378c0da8dd5010e35c43d2913b226e0e8c1da807e8f4b35c46f58dd70842))) (q (q (ReplayFast.packedGroup 6 0x379c03480d301da377c6f582610462108467f4081816a00346f980810876350c1d840b59be200346f9826f1bbe37ac26c802100d6002c2b5858b1bb6098c05a87110e2e457c3bc82030392072c6ec8051006a0d641b08de51bd20f344bc40b5816a37740068df304de377c2c58ddb04c615ac0408deb09b2375c0b9828f1ba608bc6a781071bb208242ea410780a246fa05ac00d1be609bc6ef858b1bb6098c2b5808109b244a48af871119d637640288d4300f902060068df304de377c21d8df10042375c035800701a2097c1428281050e376c6ee8de3039e02042b582030167457c38887f48103375c0068df3050e378c0d182811bba02241378ddf050a376c033825f09b237ac3fa870d0ebe107c6f4836111c900366f8802100d6002c006856b0ae215bc6ed8de7245a37746f585d7084a02cc6ec805103a2489c01a80bd06960d641b080811bca37a41da8b8e816737c4006856f1bce15c46ed856b016602f40ee8210816737c4006856b0ade379c6f584250bae15c46ed922d1bba09b4010800701020ed41f18de5088e0fec3bb84330d3232446758dde810301ec8fd88d4801b37ac0408de71be207e46ef8867001a37b40408de71be207e46ef83c10bae375c1f38de50202211c89b8def0ee61e7c1fb400d801a21640408de71be20f042eb842f00d2008447a87730ef244dc1d083a306a6124424a8de91bde374c083843501661b1a006c0811bce37c40fc8ddf01da0f042eb842f0b9a008400385911922003405a8de507ce37b447a8773226e0e841d1835309221d4c6f440b58102379c2e68591001a37c4010800703f2377c0768c910782175c6eb8101108e44dc6f78773086a0fda006cdf103f20032040c5cd010210e420c40819be2008400380811bb64e0c6ef80ed192102066f880210166375c0408def034a02d46f181ad1bbe13640d587f4835b02046f78dd7034a10c46f88021016601ac00380ed198a37746a28cb8816b10c46f880211bae001c6368ddf04f234aa040cdf1004202cc6eb8081016a068c0cf8de305a63752040cdf1004202cc6eb80811bbe13640d587f51bc6320c3f841ab80ce37c4010806b00161c44386915f2106080c94a8de9039237641b08051006902066f8802100d6001c0768cc51a56377413c8de322521bbc66680ed0016001c1788dd5206e130426f8de9085602043f941739bae002c3fa8de321e6378209bc26308420f042b98ced0ee644dc8af8c84821310dc13d8d2a820f375c00381a5033e37bc6918dd4820310841db8c28802710846868cec8023379c6ed82630bae10746308df3087a37bc6408c5d1a125552005c03104fe379c0098dd5001610742168427020237ba005cd450022374c6328213020e376c00582b30212378c13f8de71a12041c6ed80131baa00446e98065042e00bc65c82011bba072c11291f71bb246e4117832d21ce377a005c27f1bce041c0058dda821309fc6f380111ba6041c6ed82b50017002c0ec8d09042e041c38a8dda8017002c6f780131baa00c40678109011604060808de88213041c6ed80111ba6019410b913b22be04246f9828117f63772084c27f1bce085c2bb8206820f041c08480111ba60a0c6f181ad026d04260058def020e09f46ee82851be6022410b82771bbe13640088dd300ca0a0c6f181ad0d8e05cc0848c4906aa033c078802f000e375c19781ab035a148433a8135062104260098dd504fe379c26084df0fda37a2083cdeb0022374c0838df304ae3552083c0131baa0424083802f186a30cc6ad425784fe379c008802f041e37c41bb81f91bbd084e0058def00263754018808b1bd2042e21a810189be1012005c02f0016376c08082830e7e002c6ed80111ba606bc13f8de70932085c0788d45224a022414d41019a8a378c13f8de701e200446e9810108de1b240058ddb035e12640328217224a34646ee827d03b104060058ddb056600446e981af005e084c09b820e801700446e9800b056a04046f1400b84fe379c0858df30aee00446e981af0932085c0788d4500164492080c1011bbe09fc6f3810b1be615dc12b8505000e0acc6f0833d06524e2c176425784fe379c0088dd301e209d413c8ddd1bc60ad412b846e821704046ef827b03b2042c6eb41d9805e022463f410b8202377c6a280111ba606bc13f8de70932085c07891250296559415982b51a0a07646f1410189b200446e981af04fe379c24c82171a124224aa983a4802709fc6f380111ba6019410b8087034e0b546ed86a71bbe144426c856b002637bc24c842d0d8e1d6caa883a480271a9c28882d50022056c085827f1bce004c2138de9187e164a009c0131be616a46f186850202001c26d808705aa376c0088dd3034e1a9c6ef84d90a2215ac10b87148d4f004c6f980111ba600a4003827b1a8a341c0098df30022374c0d3808704fe379c0328217083a10dc21e86c71bd237bc6f5875b0d4d14460098df30022374c0d3808704fe379c03282171bbe136437b86c70eb6144421b843d1bd237bc6f586a786a61264640839e8a2309fc6f380111ba6001c0098df31bbe040435382d51bb60ad46f187391bde1264014802301a213640d38217010e019437b86c70f4600c49df86750a2213042668d4c8e7300a4011928d01a11bde0088dd305aa376c35382b51bc604040098df304fe) (ReplayFast.packedGroup 6 0x3422396c3050e5a54726a7d0c1055935361838d3e9a8f25ec2de89628d2b038c34a4d45a2fa0cd26a1c08d04a534fe19a919d2301346668c85609a77045c089897e9a474f244ec4d19a27a07cc2b44c1d82be30741564d1782be45fa33bc40b083e19da687c4f102be044c0c3d091030d343608b8d09a48e3cfa683c1131f3134167438d6f1dc533e644b908b02d533ae0e291ce99c31854153941a96272c4caa0893e99bb43c4a6547598eb24512668ce9b1e6605147774cc585de003a65cd23509c132a60bb906296030c1c3fe4af796022bda09dc1030275328e30a860b0c22185c0ef9164993f1854305858f05961a2264ac3fb09cd126e228850709352ba6314862315d11b86228850727ae1b82099c5c1026523d607288f490d30f0443442398b7e08e2370c4ef0dc1324627c9542990b1094a254167805e059a22fc61308bd320e27a91269903109c96b47f389fe1fca188c5ff062131fe0468c9e83270a740c94c6d807234fa5f9c64317e51bd62e486f498cb13ec89c4c61836643b2520ccdd0cb6290262ec5c3278124e61db893898931724a6f4c3f8b76497a0b3c01b02cd117e22f94bc987b16fca1e4c398b864c7a5f9c62317e51bd617d86f4978b1c445e24c35854a4f3a619c59f26b11fe602d90b280bb047c091805d262d10a6214840718f251a43fc4c2b81b23d0a16fc0d905bd1b1630493108cf306c433c86c49853171c2ed83a926fd2fee9688fe0971f13fc25d85248623181c30a860d0621250608e811b260923ce2cc8b7e86cb17241b248d5860a428a468c30321452326108922b0a76158a45ac2a123a922ce2ec93148a3b147467248af8b920a742c486f4914f18e499792a125c20a14460484787de31541f6481785fa39523fac62d060e46b4956867e8fe712ec24547f189e2057ca0e47ed821a5112099c4f322f104be099812f221d1f8e30e92bc8f4b1724836479f8b3614c42e0906119f51e4e27a90c88eef187c8f64759a33a418a3a9c51b0a32423434283468e9f0464a8a473f99460dac9b387df28fe1f7239cc5bb0b86293238bc63f05b23a1416e4715896a2f1a388c4b70e1b12bc25a8b548d2b022434a46f7a0f24c3a377c05d090a41f409246eb8c76315a007c2db05ba0a0c00746c99e5e3ba40a58d7a8d8f12ec82845af87ea46a42d746a7a1560ada221c42108851a8e02283750e9e027a34cc1eb24c9175e09b858e8b53056c789458ba11a03822c4c1f703f617248e54487887a0a1c0de86850a02162c04785d705fa066c07d84870b1216a430f908d2ab203ba2d4c287037a1a1419584870b120a1c0de86850a02162c2eb82fd033603ec8b3808f087a1db42ea86730c8216a430c82bd28b5121e2eb8287037a1a14280858b05fa121c0cd45e389720492243c685037a0a1c24390b90655121e280801701f61a141818505102e121c45788b30ffa12bc45345d7850e06f467c45d58d0a10f48b745a9a60a013c2f380ee8b17086c19345898d0a06f41438c9b24ae0c9a288c615054e0a9441792c489b7044c08b894089b314c431885f8892318f428c85e30d0d11be2cc8625229d0fee0b58171036e13821fbc3f707f627ea219c36320d10fee91483f706da27aa1fbd30b24510e96a338e608747044c45a4377860a0c3c58843698852482a1aac19700aa06521a5c5b124760bca0d5c2fb035505b607d816c86230d8c1d742d58b92222a169c36908050ad62e085bb174d0a6e2e4829d0be10a3e0e28c3c85033f447d082f11e4d09fe2e485f084fb189c509427589ea255a137c031003e047a0aac117022625d20a7cda1029e39440aa8d3a829f053c0a48d2084bf0bf41a1425785fa05aa037c8bd05b5002e037800a844b09a465c421788b2188c8c8848d094a0dac81d421382b60bc427383f121e9082627a8119273d081e30992c48407038c67f41f98572124c85841ef861e04d425786a283b3129c0ec41dd860640d20edc0ad03210766226837309e611ca0d6d2ab0fbe40ba0d5c5c91ca905ce36585f0826f185430382d88213048c6b1410780d60f9ca4f40e185fa0d1205ac0e519c100360e8922b03ee5084957400b83a2345a003c00b000e04f400640b38b56338a009c03f00250206aaf90e304b500961e180e080270f3c4644011839600f407081ef0dd61ab2006cdd3001a3552007c1db04210036003806b1be200840068df30166003c0088ddf04f6176c06840119bd6003c059856b0102379c0068df31be20084035800708420f04008828501a210dc0098de90ee60d4c3c9400f816600346f980b51bb616242c18df101da377c6f580811bce0f042108dd7000e30d4619800f1ba633b43bb86990fea35646f1400f816a376c6f880ed1bbe37ac0408de70782108406980b30ad601a46eb806b0016068467687730eee1dbc89b8699074204041d187f5001e0d4c6f28de30ebe37a402980251ad902d60408de7020e37c2059c0811bce37c405a8ddb0166041e0768ddf026e37aa059c0811bce37c405a8ddb0ae600346f980211bae01ac00380111bbe09ec0848deb01a237a421083c1087a0d4c3d28dee8023376c0408df1004201ac00380b301a200446f540b39be202046f38573001a37cc6eb8281050e37746f180b3225102d60068df31bae0a14aa2922d294e489c6878ddd003a376482a80890102)) (q (ReplayFast.packedGroup 6 0x19641c993791ab220dc8078a60a017133c30f865907263d0c52d900b0b8a2d32805cb7d201e2d92455c515115538be0ad815f1c5e2dd27f3c36b021a4fba7eccabd205e2aca036c4ff00d93f5e0af90389f9f13c427b8b4a9f4f13bc4a84fa396fa25645b2862729f938be22c95469c5b087486e4e2b961e0c1455e44079c5e38b420584071c5538b67eb84131c5938be7178fe7081a3f6242dc31710b60c627ccd12b206e3d5628d868a9ea33c648ab4e178a36385a7a5c36b1bb93d0e5be84af16c93cfe5be8b6516de2d3431394769e630dac9ef846c9e5712bc5a44f2796ea12bc5b144d989b24254391886986d621a41564f2583d6269a24ec63509393c8e182951d212e428a154c2a90865165e30986170b2d385e2818e1729c6065278cc1eb14c1385e281848d1c2e065402c9567206d3c2e28d83451e0f0a847338e9328c13bfe4af84a712a93b8e31391949b4303ac0574017802e36826c2c0171b091fe600b87f89a33005c68c4ce1802e33824a0c01712811d4e00b87528a23005c2884ed7802e4c122c5c0170b153b4600b94ba9d83005c89e4d1f802e347a14ac01705290c6600b83189d73005ca834e93802e44c2742c017293d3a0600b94a89cf7005c7834e77802e516a417c017105d39b600b92049987005c6614c9b802e326a733c0172119397600b905a81a3005c0684035802e00d2727c017204d388e00b902a8f9f17249c845258b7a2dea28ecdf526350cde0e28336899f133c27c84cf0a4a1f3c31b851d0c36196428a868b1da6375c67cc1b502d6118467c4dd78a2a551ca4684e49ab320dc52b4525899e13e42924d578b8216ec5a74b5d89ea13cc4a847cf899e153628a88e08a93071408992ce8a8f40fc27245458c4e11342a485470a8a15343e745498c4e113488686470fbe1dfc379854920fd2d6e2e68c7c8a4b145425f852494ab12d471148f38c664cb2444c4f10fde45540af8e250e551fc6a0587f08f2b170c444427589da09d23bdc533043a0be439887c30c6a2c1a322c4a71565133e4f184cf0ef62d5c5ac8b5d0c8a35641fa84ef1bae4e2a3bdc4cf0ef627a41b985c11aad1dee5b7844f0ef63b4c282904316f51dee5b7844f09e62de45bd85350ef635649c5477b87ea16f491744cf899e278a322c45116a915b62cc89ec899f133c5b78b5716ea170427987d50f0207645b144cf89de393c2e084cf16ba2d7c1fa853322d6087452a90fb0b924e445ad44cf8ada3b4c282844f06e61704277877b07ea1914267879527221ef42e4888f14c11dee5c19337274515b6227877b11e62e0c2b68b809ca314cc227837309de1f3a2b6c53307ea1704277935b0ada41026ebc5cd26b523ce2e0864511e51dee22783730b8213bc72885330f122bbc6eb85050f5a173434386210ef539468108b7e9baf0fd46eb4e4f89de2d645be844f16f616f482185051da62de4312853520811916299844f06e613cc73390170c8a4102712c30305e9388e09993309aaf4e649d1484f894e2db2425cb5f28c62df2422c1eb12b11a4e2529191160901c628a868680db1454293406b8a2a2c42011cd570279005e011884b002e213a011c0711075005e038806d00d6008c00b846509521a4a038c071097a211270cc4af2a450dd61a683749c2313fc25f4863821a3c02038c84510c601c425c884b022e1294a91884e9c1f17043be4e0d85fa0d22349c1250d25382e2de9254826304c40d892309c13044c7804e0589fe4b9a24ec1350939380e18b82e09bf712a483f4df389f645da6f8cc57097618249864def81ee13040b04ded838a4baa6f5c30529a640926f4c2ff04a9151e2a38e6680e301c403583ec9bcf1214a4c4de589fe14926f1c15b2a8d21a6086848e908713fc42143bd90d237341de901c82ff185430586110c2e164ca13817e90d3406c4348dc09bc317348544c0d826a30326efc65d24253776281848e9bb714ec0e885629bb31c6c15586f303c614bc8e04dd795de475c63e4dd59baa05f40bc8e829bab001c0bb8e189ba7199c2f44dc789f213fc23148f991f23caa6e1c0b900f50a4e1ac83e3052536ee49e815f161111163a781191be9028605084449b1336240804db1810a022c7024dab9342264c283898895d3189c5744da9883e102c22080a1a34202826d3c4b91b4b13fc2474da1a04e12326c8c05103f614dcab04c5f80a2415405e922718be07446c885832ac136466d0955b00a2415405e8d91244d36860289055017a489c62f81d10b0a558262fcc5f0abe05ca6cec6890a41364e4b1896f12ca386c8904d9183a23c240fd4d8f884a111a62fc05118bd36367a58f470aee3cc2111c05703f5073e0e782690445069e6c6819f034e3b5a6c6cf191da100ee03a8c6d0076001a6c5c43707fd362683590469b0b02449924c13810e304a6c1c1b5112d35fe13180df20ea479a6bed02920664d026bcd1cd05c135d648c859912292b6e27b84f312a52b4656884a9096a2b9a568cad1095e2b6a6b8c191253231826b6c1eb08dd34662e58d1903e220ba451c76d260e228c2454c9d836e10d4866803119392a6e30586150b1d2a5654d8a950b7e2ff26b3c26f0e0116be228815f0b5d357e337940d048e17c26aec2ff123133ee2cd853119f5356e31f85150d15356628290428b2f10cc2cb46a78d4e0cd26aac651094a) (q (ReplayFast.packedGroup 6 0x2d1a0bdc8a9137a04c4096817b228a1f7c3978dc522d2057c0ad87dd0e4a18a418782b703fe3bac81a8431246206bc28282c5039e13e427284e30ec2112c30486130de6164c298853316fd073e314827516ae43dc9d785450b76073c28687a30dfd0b1638d950916b105ee8a287df12b20c3c81a85cd220e254c48e8b5d275d04c6096864511521a9c31482af06ee04c4252817b127a37942828d170cfe2c2440086930e364d1a0bdc4a509fe18a419c82c5066a149c28290e10cfe166440088030e5e1ca46e282f5056e05ec44493af0b761f6a162c4a5058a149c282814d1e290b1616290ad0926255219cc4ff12b2149c28288a31a2e2dbc22c8338826345143ef87dd0e5e1fc417a84cf1b764d440e281308d4f0abc1bb8abf156e24bc55086a7094a188c27f8527155e14142e084f7219d1a9e0e287588c8b04b44098645108a0abc1bb88ab115a2c1425286a7168e170456d88888d4f129425384f5112a222219ac629066a34fc16292cb215a1cb435387430b3210c424987fb02be1cbc2868dc50f3a457c89448ad91ba2d62455c4a512a6256449e895116ba1704444c7b7208a451c40082890a0a4d0429385cd109f19b42f5484590260abc4278b608c8b204c3228ab0902704b440982af0c520ddc44491450fba1c9415c948726a207144228952911325846f68b1090270abc55f8ab7125e2ac431184f5102643da3cdce0d04be47c40de88e089970c3c8a287df0e5e53849ca82f303c6222452c412d937a22a41879379228a1f7439287df0c5205d43fe903508620ae443681af0e5e18a40f7812d16d214cc17a84cb0f3522a615789f28e7f0b5439f48a5a8f21ff2444c219032504c68148eeb1afa48c43ef87e1026210c40f7812d0e5e532c5a48e0f0f3521b60f78b64908b18a48148eeb1afa1d6491887df086206940a281ef025a1cbc8c2879b2995209625a92749027170455747f1861e40c48aa90b10a0a0bd40ad93088a4b057c27885248f2b046478045f9861e188c6be902926a61f7c3ee87e91dd6069439787250e8e10c46e282b7235a038c11245258fde45548b444cfa6ae2dba13ac275099e254a26cceff12a5133e27a84f116ad0dde26783771541133e1828307157d08ae6b3941483bf077c11542af899e01ac31b8c5680db0aac38f87bd16b6441a035c06d16fa22c403584cf0c3e13fc3ca906f16d62af453085c309b2257c7178f190a4a1cac5c085310bf22dd422c82af0e623c4c5c145f98c6a11442fc8b828a4b187c27f906f06063d4226cc06d00d622c43ca8abd099e2dac31a861f09fe41bc5be854d16ea3c642288b83055614cc617449d8b921dda036c49d1aae01b20e0c31723d101b624e806b0a4a136403688d911561e52036c4cf00da07ac155846f0e3245540e0863d0bb21cac038830329822dca0e0cb7f16e23c4c22c8de280db070430f84ff20de247452c851500da3b4c2528a5d0b321dee0898d4e89b31494267861f00d613fc837849d09b21e54409886d115222943bd88ac8f2b236428d83170c7e53e47858e6718c5136624e8525099e187c03584ff20de070426c8795104a057c3f8845116d207ac88f47f182be1fc42fc8d6d16fd20964aa884512ba11444124795838224bc55981eb08a21fc455c8531289d13660e0891d14ae28f422887f114ba14c42cc84d90c6612943ca45f98a6608742fc47958fba191a3bdc15f08a22222292c4cf0c3e01ac27f906f093a1534292877b14b23c9c55a477b8ef620dc2778b49155e12bc9ca477b94ae294c51e84af27ed149617e9257062e3c2c46c449d8a4a127239fc61f2a2d127624e895916ca189c7a194fc893b133c5b2862700d619642a6836505fa2d345b78a5b1e8611445bd821d07ea4c0c29a8b790bb23b4c98a85051c2e2adc086849c89ab0fd4228815f21361352292c5251699136631385310b321362263c44b2a6d0be629886250e7d061e2dd8b8280d70be403584f716a20be403584f70f2901ae17c84cf00d62c3c0e281131c5e061a035c06b0b92131c17c877b160e12bc3138113148a353a3bdc77b0b821e565a481131c311dee0e287b7182a1f7c181902f26ce1cac5b3406b898e1dec26782f91c5e2dac53081750c3e196457e84592a8e14540358ed3157a18fc3ca4afd899e0be47178b6b14c22dd42288b8311122d423caccf90d151dee17c84c70f2a1dea522c59927222c2a444d1a9111d17e693485f88ef71edc3ef902f26ce2d9c444863d0bb201c45b144c785f205d47a18fa285f3356448484c705660be4267861f0cb20e4c3bd8a611c562dac04b927c8ef7131c17c84cf0c3e19641c984eb0ef612bc52b8b6911a314cc8a5477b898e0be4267861f0cb20e4c81487df0fba1cbc392877b272a29123bdc8d5204a295c10e8b68898f0be4267861f0cb20e4c3bd88e10a2a23445308f1917062dd4155821d0e3e4c8c3de84c721b92346267861f0cb20e4c46888e10a2a520c10e8afd0fbe40bc5b184ef16912bf639787bf15fa3c8e2e6928706060bca468ca5714be2384313902f0a6614543ee869b08a229623bdca3d1fb207ac8e142f99e8619742a68f3e80d73c8c33a8b0d0a661dec10e923d08a20be42e68b090e6201ac39488d10d1935666ac895f12b2255431384af21ee17044a84d59899e187c32c839320161e5480584cf0c3e) (ReplayFast.packedGroup 6 0x2a4c20087da8e2b005c03088b3094a133c14d8758899f018435384a5002e22cc3218021097e1c541d484810a0a145c73385ef0b9a4bcc5088a1d099e28ba38ac0610d4e190c00b84bf094a0d7c14d88b300420fac20094eb0902141428b85131cce17bc2e692f31422287408b8007099e266454b809b17610d7e030829b1526005c459835f0d4e14ac61d902d29d61f0c38a879da76e522a1afc0611166005c14d8a93094a43bc1af879d187640b43edd4eb0e2a1f0e70d89f509ee1e8e27789748e2b42f438a479d80c2005c877835f094a0a6c45987598a5213aca3d871594223434513435f8c82008432d84810a2e144c73385ef041a318c1a2834919360af4077835f00b2397a240c4f90a510a9e16582a686ab318ca1c8341057e0a9a00bc4811be61904030884311661cb4311802105362a4c27f848d0c26116c38a848f27c61414252820b25e6005c2e6869d0eda33dc1aa471580c20a6c54988b30e5a188c47087151bc91d1617d88ae8a7b12ac50a4481890214f4030829b108622cc27f8c3b205a53ac296806105362a4c459872d0c461c56252869c8903379424085288d3b43dc0bd859f29fa244a29ec0610536210c459872d0c82116427d9191094a1a74282932125e6173467b85ef0b1a0a8429e9571205a50540cd8c948d3b13ec294458382be214a035c021198609fa030c06b108601822a2c61f1c9e3b42153c2a70bdd0ece25292f2874f0c740684335a4ba0faa153d1631aa2083633385f0831b198c1d38581020a371a0b7c8cd1e2d018603580610bb217742ed85cd076a1904321802105de083410588cd0b060cd42828715094a148c9798a1d031a53a434e879d0c220a9c16783b31a063a3c2a295591a5606dc0c8816e8a8b0faca4c8d62876709fc2ff854503ee190c17783b3288e23e47ac469d9926331c6658ccf196a068c03480e50842111c044826b0d391c561f6935f20aa30ec353c4f90a5917fe311948e8a1b1c548a28f491439083632182ef00c217742ec820d054e0cd4a7482d703764fea19ac52b00c2176429484eb11c21734252833513aa4e3c4e94335866a17fc0b74335a81e2812106c64305de01842ee85db0bb21734320802105b20b7445e81b9198204f40188105041a0ff427c91de841b0c0c29588e1094a40d450e816f8a1a3d243ef8a1114061dfc0ec406180d617a42e485ef23564424320864300420bbc19a820d1a5601842c683eb0a7a05bc92e8585827a358a030c06b0bd219b46e990d90b9217bc8848335041a14b42528021235634ac63f81f70c820e9c2c283e10d4e327c7408061021a4fcca4792768d4f4424011864305de186416d942300e2415c6b146938c4e394219ac5e90b92190c17785ef23560a2433685b90c8200842c88a9b0b1e04dc16e833526c2184c18188bd198214b427380eb094a395c34989d513a62c949c746938e2a41147a48e1b140901ae691869300d6176439684a50b9a17fe183903480df044c0e28e7880d71a4c2528d230eb214140358c9f16021cb2035c7590bde19042ff820d0bd24bec07685c922121a9c30f84ff0cc21d1432182ef08661634037872b00d60b44a568f3d064f3bc40a58d9e80df30ec193806f2a691d662ad86a68d271a9c34987590f46176439647a38d4e1a4c3ac85dd0bb617343218de50a0a13fc33a92db10021c6c3d18617268e122a3d1d4e90d26187c320879d85de0b6c0dd8f0500451d6632085ff041a16343ac845b06b24792349c4ff0c2614f4349838d23c909662c8858f0872544a111c255044609623c8c62f0e191d663a290688bff164454d858f0c1a17fc21980cf0e8b02fc9d946a78c862f1425f86a68e5b1cb44f9473181aa4422396c59f145d1c5654987148e5319b42f447158fbe1f8438a89f5141a1c9e989877d12e91c5670d87b68dff4eec50646a78712190c17783f71fb51a4e709848a8c8b0ccc1448d368c5f167c2588a088c031fe424645d7896e2db22a2cb2f166e133c59f4525895e1c52286cbd70f262662272c5db07521642267c4af099d136628390c4899f113408b86271e921f7c3bf84770aa21f2a265c8d9087a4c52249c45109e2307222fc4f908be325223ac82512ed0ece4128bd6867313d4276898c866b190413c827b0bad0b16155874523590ade276940e84eb144c47041ff81f20eca0fcc0f905b907be18a80d0839f113408c8df508e9061e49e84f7160505ee7e78fa712ad04c65ae8adb168d01b60968abd026205ec4af82af170e0c3c3178b7d00da061c5ba81ab14c22dac09a923324f9061e18784f102be1e445b5406d92be2d7c27a901900da298478c85c319bd01b60c38b7509f20bec32d85c90ce6180418795090e3245548b482f302b60864273819307e2078c0368b82830f18bc0af844f22d21cc43e18533170505ee09882af05d61e6a098c12d161e0abc5c38abd02624dc44af4131825a0abc5c38b7d157a0c3c1918187161e04c41748cc906ca3c646068b6a826304b45af943309e62d42096c1ef025a04c44de88a902f6073c43684a503f21fc48c88719268d07e6793830f1a2e141c44a852483df04b448441cfa28a1f7c3ee872f039e0c3c17a87f102be132c26741cf83de25520bdc8a9137a04b40bd84d9115a073c56d84f5168d073e1878629096a073c393880103f22d520e7c7b70b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d40b88601087606fc82a835f07d60df418a435f802e171c09885e902e2180421e843b0a5606fc29484eb094a2384010883320f23b04962836b10a50c5600b81310b8e17a445a81710c0210f447088330ad20dac3fd84a50a5213ac42941bf8b8e17c400d8385285e22220c6c4f908f505c645a85c70bd217c401085110c3a2204320940d18520d7c1be8315276200349508f1705b2063465e4131802e171c3218021026213fc76c84451d0205c40f88e4f053617c42f4829f00f60bbc3508c1b0eee47fca5385c70042330c12381bf0ac51a8627f8cf482e3005c09885c70bd213fc0b88cf50c03171c779447b8a2e14a2222c01b070e0b2c3ac43c789e213dc5d242cb9db2187401085610c261834303860082e3171c76c8641255e503429b9538829f0b0467741318c86005c01385c708f607c40a7873f27fe04c431181710be217a435081e303e6091c165836b20fa4da486587e309f20f1a167c44508e50b2e23d80170b8e17c414f86a10dda07cc2f482890c86009c0a7873f27fe05c40f8888b059e10ec177870d002e15843218137060612fc16546a1802e171c2f485cd08f6190c013814f0e7e4ffc0b881f1111615a483e8ef3019a1c34a8d9034878f1c3435042cf8b8e00842b086071d8245bc1779494859740d48a283c70fd2450ca7941bf826e06e416e4171802e171c96184b50f3a47a20a7c0170b8e0d74957853720fa04843ed887923aa005c95783591e12176ca0686412542317c30e8021053e091c661814f0596326c8c39200829f190495080b723fe1f8c15f82cf09f205c40a78523037d11ee00b85c71146005c8ea80170c86009ca5f81310e7e1f2c1b5870d08f504c6098859d0fe3215c48a447b97e643dc409847b280a113408c89230b7e261a3e5c0170c86009ca5f83af0e7e501c0f187510e1a12fc3e5470d8e1a16742558a168f970f1c09890bd0f96501408c87f0914700cc00f81f5052111ee23d87df228a4fc485241ff917a07fa3fdc7fb29091f2e31187ca88f71dfc3db847b2809225621d948491170844a5393d09113171c010856917fe20ba442c53b042204da436cbcd0b7a2e2a429cbf30c961f7c3bf90f727e250143a79441121d1a863508445889e113422289808d431a842394845a4a2475240bc3e318be4a82409d145217a1f7c97694048ff723942f447f1923a17144a847db8b8e4b1464b85628f3b0c0c19e90af20690b7630a82dc8eb300842b48563070e3b02381d4c9296e15a216ec60705ba1c0c16d42c984ee0b2239fd4c513e51c0e6ed824e856f2f0415b8be48d3b18fc18f8f548d2712d42578bc08c8b16f41fa93808bff13bc2998be6882b13dc4fd435589f219ca00bc01706aa0a9c51589fb0b7a210c50a881d14110d5620a801706aa17342ea858d054e190c2cc8a3113fa17fc6ba88e129aa145442184a5047517fe98987df205e15b22eac2a70baa188c4ec83070cfa40d440384a508e917562cc89db060e40d425a8843141511d63a38644882b005c15383550bd217bc2dc866d0b920a240f0863f0d0e4a1c28a83030a5a210c252823b13b2287c90b8a08847716642b689fd146228843498a0a83c3530c144858d284608ec4ec8a29145626c418381e0847716644fe89db146226cc18391ad208a08743a18fa50e06105411d43b389ee2e321aac3b3002e0a9c421831706aa11d42ea88e088eb0a6c23a43558766005c153884305360c5401085e90bde1cfc1508e6711c2222c1aa8513225653ac00d80ac8767005c1538843002e00843ac83b311b21d4c785833f18c50ece2e6829b0b1a11d447094d50a0a0eca23ac58d0c4617fc4fd84750d3a1e4625a8a088d3b13dc311914521ee1f7c2e2871b2a1229e22ffc5ff0d3916362c68a2e8eb3005c153829b00424c542f485ef0542106439f94d5094a222c0db8e6708720d5428994eb0eb240b41f5473fa62a005c2f78bf30bd20a842dc829b024602bc34e8a1513f63e7c40e800708ea026c53c469d8c8616646ba89fd09ee1c2a2ffc5990b8626ca21ad309086a0fba2c6c599146915b62cc8a1682cb0bf427e81650a19133e2028033044d0a9e619856d186627aa030cdf32ae64c2200bc2a700c2005c14d812305fa238428084cf017606dc286c8850435133e0308017054e048ca6a84a511c2141445986432692133c181850d0ffa1cb2286d34902462384459802106aa399c29085ef02ce50a42434355804202fc21c8e5d06aa03ec16a44cfa9aa238401080e10b16469421c8335097d0a9e27f806111660a6c15380bb062a14b44218529094a06dc28b941f0bfe2a4c34e80b70e7d0a9e03088b3099e0c0c421872d1076129445282a6899f018414d84ff002e008426782fd11c2046c070811d0b160a840568513206e065a267c4ff108614b4153c06111661cb4311829b1526005c25284cf0d3a144c15344cf952609bc34e83ff07df116427d8c9501f6139a1aad4992ab20faa153c6410042116427d8dfd18ca4c2409e93610252250440b858d29ce179c153835486bf00847338f9701a1005e00b84cf00c21434a6a87c305362a4c459835f0e5a1e4485e435f899e0184459850d06be0a6c549801707de1004a7587c30f3a1d6238ad531068514363218017097e1294267835f00c20a6c45987150a461d641f583a90a4206dc612850c8eb3) (ReplayFast.packedGroup 6 0x12dc87b412d825a0c5417f80350c861404153c171054d0c5601a93ff062a17e648485a993de1fac2de89e282ff13e40bf4315825a00d4321831505fe14040b8845f806a0a9a18ad3ff006a005c2ce84b1138e18a432587df0e36542448a417f8c0e1f6a0b8caf5004d04b601a870d006a04b408293ff054e4e4c0f191c10a5e11b422689e6825b00d49ff82a7002e190c2ce84b1136628c44e382cb13b604b448a8501267e009a096c4b104120db44fe4105802e26f201ac45f025a190c00b817105ce14dc731810503e2008494d8e4f0b963b6430f94c9183600d431e84910c3241a40bf403588be04b429b8e63020a172c0f894c90c86005c0b882e7006a0ddc1918d97183608bc2b58777062a091c7be8d7f1f5505c60b8845e8493190c124445f8c8604b4a858027006a0414245940d03c6171c2f485db25de117c25287ff02f614f61f7919088bf00d4096950b020a4abca0681e30b8e190c01385e90bb64bbc245838703ea41e40e8845f02f642f44b08a63170a2ddc10e815f2645122e2458a530b7a297a245c5bf0b8a2d3a096c035002e04b2098c5150261111693b864b021a1f7c0ca872f0b5104c66c1868a806b041400b8643004200d43e785c909fe04c4957940d03e211140f18e4f0e060bac96185e9183617343bb848b090a12dc1918fcd296a2022098c0350f9e15ac14d859f02621cb4691853d0bf1122e338848b094a1c4a041c08311b636f46d94857a95a367c1e48fe0806b00d4957836b0c86542c013885709560f5c4d6890f10ea27da42bd40d2a16190c01381e3002e2ba49c994fd1209214e6ed81f4908b2634277896889cf13c45d1422b89fe116498484e70a2608aa40ec0210c7a53e42ec872b0636177e73385ee806b12dc2ef86290c961f7c397859f136228ac01a821d0e5a224417945df8b3e04c2141c123000d0416082950b281a078c141881d0bbe279240ec01729c21e72141c105050650340f1950b0b8e005c40e84b1094e17a45828ab31bc22db240ec283020a50340f1950b0b8e17a42e680170e272ba432587dd20621c4c404d3931399201656984ef15811e769c98adc8eb34e4c4e04713a96a19f2317d3f128010a0e0b882828bbf12ac502455d89f2325218ad0e31f2e083a141d4bf020b04149c88667055e18bc2cf801702622824314872b1da618f42ec82590506141432c8a1507ee27ec94184f31cca2022096c643025905c69618017236504160b8810513d50b2e10e8712820b005c574810482e3005c321859f025904c600b89c4820b167c3179275141100d600b8643025a167c01a8a2b13620c3c10e933b228900d600b89bd0b3e271200bc1050262005c01a83810b8e542c2f494071db22394a184035820a04c431f8659002e18743218021062a0b2c2e581f103e63b640b88e81006a393c30c888b0aba1e7407c8d1082e314dc0108ed90ac24f8c105817085970c5409880170b8e0414321907903aa177c2e3863f0cb21874010938d0a060bbc165800b0e2d177e00b81310c7e04142e3907903aa0c74a8586590d3a1ddc09e8301062e201218ac1050262005c30e8643062a171c8e085e90eb2184c30a853b0bbe529c40e879d027201aa40ec017020a0c548e0853b0262171c2f494a70bbe185430987590cb2187432180210f3a22f407c81391d261ddc2f88e6701d62262409c8bd168a0b823edc6130a2a32e4038475789e613bc53b446385fe1f8a15bcf490c96189415b41d7a0f243540fa846303ad0a5614a82fb0689015e02b805b03351446065802286b314dc950835927c5041609880170b8e17a42ef80210c7e196430e881d0eae15743ed851106fa1864082831f00d641e457c8462820b187432c863f0aba00842888619063a542c3458805020a4732402d22705c11f6e40e875700be04c400b940303ea171c2f485df0d3a01aa3abc131002e171c2f485df063a0084a85863f0cb2187432192c50c2a14eca16888b0fb6204c402831f0eae17c2402c80525891f6e00b8131103a171c2f487db10a61a1442248538c8612fc29548458262005ca8592c5063a190c40247dbaa16171c31f86590c3a0c5c46c835d03ae222c42287db23d24352422c6151af247a483c481d8262190c00b863f0042542c18e91c10b8e14ec44586152826204c40285e90d0a17c418f80d101d6184c32c861d0a52238466282ef117a13ac09185b3281e2432409c31d0c7e22d418b88d901a206ec170480585de22123e5d0a5274a0e8a3cec63f0cb2380c662431d863a1784943417186fe05c23c6d2c7142627e42798dfa8e7f27d427b890c8c0313cc485454593a2274c40e89d488f7181c30a860d0c26187400780f9027a032c0dc888486bf1e34402867e862b14dc32080210ac64f6c330838706fe4f942a241718a6e0e1c2a24131802e171c18a8ef3002e171c098883302e218740108d19003617c414f90550c860a6c1778c1b072617a401883150ff612945f991bd0b9a10f429484f9054640d418188852382078ca704315802e171c09881710536008468c88330c3a190c4408641281a30a440b806b02720bbc60d839302110a8e48d8a112656289a0b8c0170b8e04c42f491bd0be200842888171054646ac07693bf0b8e2204320940d070a0df483c81f525de376c42292a123fe0f846e3852c82e3005c2e381310bd2)) (q (ReplayFast.packedGroup 6 0xc8c0b4803510f2190c1738f590bde078400b810505361f3c191864305ce00d443c8fcb1fa610942f7829f0ad6008404080b32226330c7be8e29033a09c40e5808501b608020f0c2971fa63d642e492c1003a07845538fc926c216420f0c01d070608b47e28f9d0aa216ac51541dd8706016c247416982d204142e48035002e008414d81e10c3a346401881670806077406780cd28260ca405b839283c307c4082829b0b920774a09858d0bd217342ea41dd820a078406a816903ba19641c941dd83ba07c60b49379020a078414481d50b9a1f3c14d8879206a1e7434f89e083c309fc08241d7aabe083c0e8825483ab4eb408240b38bde041414b87cf0ad60a6c11780172abe083c01981c907fe21e41918fcb1f923f4c7ce8425016506fe69c822282d304140b480bb017e01aa0b4c169019a04142e48021037e129472e852a837f00d40828021037e346400d9113002e05a40678081042a03342e4941305360ca41da8e5d0a52005c57d84f90546190c00b82e710ea40d43fe8f331c523df47e580e5010a019c1388d32837f005c08285c9006a05a4a098081053618042c688a903aa129413f85e9051210ec1f4836b037e510415386ff0611075608285c9006a05a4a0980170102163414d88a9020a17242f485cd1afa075a040c0cf0b92176c27285ef19ee083c45d808082d304142e4803500420adc32c939103aa078430e8d1903e2006c018911306ae0ffc0b4851b20aa14ac1f584a506d608ec33984eb020a31240f18017025a192c3ef877f059e1d6211dc51b2a61078608285c9056e4e4414d8715020a17249c888a904fe0a2400b812d0c961fa43a38af9066608ec60f860103c20c142de84d0856f041415b8319002e2ba42e488790bd2173418a4319923628443c98a1c862b190c81a867d094a2cb423a8806856f005c124810483bb04142e48ef283af0a9caa087ea83ab17240108cc31d2617aa082c315020906fe2b68a14820b04142e381dd006a17a4a0986590642005c3218ebd0632177ca6a88e105da129434085150fa206fca03836b18aa1c345f881d5056e1f7c3bf83050f1a27020eac9d5035a274a0dfc5c70c3a07540eb942d037d0c6600b81dd020a171c2f883192212504c20c81410c860bb4084431983ba04142e39413063105a6230851f02d213a221fc6e71b5a10fc787410583ba0c842f385df02090b2e9d48b8d09de2f22082c017025a04143c885990c961f7c397875309e626a45638b1905962eb22ccc1050f222a4c44241059526005c2cc8693020a221427987ca910b005c09690f68bbf008417e88e1115a146c28c85de8f972f6456b8b29059629ea1d9c88507651d4e56a8bd314f2407c59345e795260c842f3871591561e422f3c6010f95106601085f1237a44246954319802e190c1758021063219bc1a485e71cce146c20c4319804217c42f482a10ea60c6438a48ad8d0a3c2a39fc34329f20c6c73b41e1802e43dc2fa86290c4a4ff439f936315e504b6312812c83bb0c840ee81e1103b171c2f48ef3087a238218ac84300690786190858d062a0c842ea85cd0bd217bc2dc81e0862b077400b88e129aa1414252864305d6546412f41dd806a0c542e388330642077444c85e91de610f429584a5103907761908315002e47542e385e91de610f42e6864305d64bdc29584a50a5219c40ee83429157166434943b3876625da454c9d90b32276a40ed3f1002e52aa3cdc90b0b7a245a22fc44f1fad0c8601a8843002e0c8422f446b8b8e1874842445f88be13ac8bd846a8c5f0c14590446b88d628440d68a1c88d7005c235864305d61e6c43c88a508d50d06175834088bf005c22f83218bb21cac769881d0a3617bc13c832088bf11ac00b845f255e50341b581e329aa1294317445f88d64de422f479d802e2732317d4e10c5e1e7222fca9308bd228e2f790e30b21226644c897f09e625c244cc4f509ee2e52444d37709ea13cc49f488589ea13cc4b44679886219e243cc01710ea278418289cc90eb005ca5a4809a786249a3f5c01712091f6ea0b8e228e7f005c4df472d94fa29e42df8bd288d700d418a92f52a164abca06836b0162078c37b846b002e1cb4275917b27251cb63968ac109ee24ca396c4f509e624c2300c73f09ea1802235c46b13521cb4a0287fe8e5b1cb4495944112451cb6a848209094e417c2de8a8488d70aac391908f0e5a11ac48b85bf0fa91cb6a02865e88d70464003905f013616fc4ff4315862a11ac48184f713511c4e58c84f7128d11ae389846b082b1054489446b8e5a18a427581eb11a211ac39f472d93fe13dc48b4713802e241427b89be862b2a4c39684a5062a1c4c3148903136226d43ea87ef0a66423c15687eb0d3604344d5919128ae26ba396c315241e1c4e00b89a288bf005c85e90f70c52273218ac7d527a6423c9368912854f005c4e0412d8c4e18a4571410597661c4c5644035825a00d4321872d0a060a9c096872d062a190c22f8027271a04144f789a7139e279c25782ca8e5b0c54096845f121204144f184f713de16f427f87d528b2423c30982ab03c6470218ac12d006a190c18a85030e5a0a9e17f82a68e5b04b418a864308be009c9c684b70b3a00d400b870c8e2729b41658b1a8e1b28c44e389b30596276a18ac59d006a005c51889c7122a27f431485bd09ee) (ReplayFast.packedGroup 6 0x90493689548483172c419423f800613fc31486490fbe1c6c1ce8869242901b6008806d035908ae31486490fba1c9418282b9029a3e6a0d6c4b5095e2812036c011096e18a4001822b0c921f7c38d82ff0c3e01b42e58821035a0ddc7cd8153055906b69a387d280db004425b8643035a01b2115c0110c862cb432181330a060bfc0d681708267004425b84af0c52000c321813300d906b630f83570726448c191865b283e02da099cb3101eb19243ef8533242a1bcc1b580f4802300444e481330022000c31486470fba1c943ef871b047e0ab2099c1ad0266000c31486470fd21d1c3ef872f0e3600441558deb136907964ff877d144506b600186290c8e1f7c38d93450022190c17681ad141904ce4ee8011826600441d4800303ca26ec001864d0fbe1cbc38d87e113460aaca688f1303c627340ad940d137e1c343be93331386112caa341e5938a39a44d14133802204cc001864d0fbe1c6c9368904826704cc001864305da08aa099c0110c860bb40018132835b172417f81ac826719343ef87a9138a26fc4618133137a270425c843481eb112c63d4015a49639840cd40118022000c00a86290c8e1f7439287df0e360ab4314843b028a4d4a00ac6290c8e1f7c38d926d120d004631480030c8e1f7c38d917301ea190c00182ed045618a432387df0e5e1c6c0f28011268a407c4d540118c8603d400182ed045600440138675281a00520f2c0f50c86000c176822b281a18a432387df0e361f743868535055a18cc26385350a02000c31486470fbe1c6c1568425021a0e1c87781b11ac5005600186290c8e1f743c387250fca1ed43ef871b107e21044d289db139e275415581e52a6614d4319839b0706114c00a4011a81a171c2f485f11d7a32c449d801101d6434a115c61d19ae0e4a008c543076a3fbca038f5d1f1643bc6d180111fd906b627f877708320d4466940f5800603d40d686290c8e1f7c38d87dd0e4a49b419441ad800606b412080f507de000c31486470fba1c949bd90f7045610ee18282b887df190c1768cd719aa0e4a120c1ad01ea000c12086290c8e1f7c397901f1361090632182ed05fe172412084350eee0d468778c1a81eb06b400186290c8e1f7c3d492e315de1efc2dd87dd0e4a1cbc38d90f706a2235407a42418a060bfc2e48418835b000c31486470fbe1c6c0d683ef000618a432387df0e3606b412084db0559109638d943e8483000c21284eb0481109600185bb20b906b600186290c8e1f7c3d481ad084910d647b8cd3072510964ec93ab25c506b600186290c8e1f74392864305da109459881ad026a0d5c57b82b8884b14042e482ff0006191c3ef87a90b762bbc1b5854508331ddc3078c1b091a31ec73041ad835a2cc21a8c5bb20521f74314821b21ed03d6025918f0a6618a415681e708da552c1a880f50d2e115c262951c87df49b44a343eb86e211da1f4c46926650ea62df85bd147d076e80f8a74836305048fc91890176076a0d6c1ad164d005609a90a3093e128422a845103620054287439da4da260a1c1c5350ba20e742bd43578cb20d920b1c13f02c60502194c98311aa251a190c0e71b1d0c66316849a862b180c651426981ca09a2125c0e5049504c63058130861306d488541678062059a09dc0871b6104be166813a809b1994331804d009e066a032c065025d0b3e1318e00820f014c08342b781b624e2153c8090e0909de13b88c8854718a4a7e429781c6347205ac1a501690a36071828c813313bc04c42718d262f6a134c4212a9d092e0d281c6848319343ef871b0f5214cc7988aee847f044c4c388d5129508ee001905c82530fbc1ff80cd025210d2098c6170262551a030c0cd00c108ae5df84f3158e04d45cc4225929e13dc5904223810a30aa10dc533242a119c34d4215842a2644277896c842b13c427b8ba684031f548ca87ab0be6189c314855315c107c628094eb01f6086a0f0c4b929a9075e5d884f71331059605d816483ab12bc5c441c9827e462422e930c837f12e498b8c910a7a0dec1ff419d833a211201ad191006a08aa0cec4f709cd02ce70d80b309ee05a62788b8a820b04144bd84f312d9041627a84f7172102ce70d87a31b2501762578ae0806b03ec02e4003806a05a408285c90006504c035851b2245000e082800302d217242f486a11de502061c094068007041414d81690b9200d496087cf0ad6187c00b864305ce000c17f850303aa177443c83231992340c0594003820a0a6c321801705ce05a42e4803525821f3c2b583b5004221e41918fcb0102000c2ed85dd0166091c8cf823f21c6330c72a8e291f3a3df40ce9151010a036c03382691f92107c41440b39f9617241178c631f56075c0df80e71efa07241318c5a80073f2c14d83b5004217bc4518fd3052e0a7c8cf823f21c60ea421280d11c523e747be819d010a036c1368067000634046cb841308160f8c9b08ff68103005c082829b0f9e0c8c43c864305ce3d640598c63049638a40218fcb01b609047ce80810bb601ac0ce856b045e07847be806704d2089433b84211f924d847e341e1802e041414d87cf064600d443c864305ce3d640598c63049638a40218fcb01b602042ee85db045e0ed4107803307fe36a47e440b3802e041414d87cf064605a42e488790c860b9c66487768103005c082829b0f9e))) (q (q (ReplayFast.packedGroup 6 0xbf4286412da81a475414e91d5053217446d080030259174619e833f0d250a668ea829d053108d60918fa91eea3914765823512410a6614c94068b2f000c0b4847a89c7153caa684e28533165ca0191d501620a6410885d1067604dc8e045d18b8e0dac05880030c3a0d0c1aa831702d2226423d4597a0fa500c1b591d5067a0cfc05880030c3a171c1aa93b9053202dc108816923a613ac23d85d10c2a470223dc0030c961f9ca574229825237ca0efc641128a08a449d81df019e165a098c56508f604c234bc61d2362158a349c5c70eee395469680b68d0352548e682d685bb0b742b1464b8746192c5ee41698c46226c3ef877f02d1179e27b84b7095e2552258c4b71e5502c6058818305fa00421f4c2eb1eb905c6281808102e1060e2e3861d250a18348e040b18162060c25283e9002102c60c180b10e21060e0588183121a000ca0680b103064ff43bd41838bce129c25884a5030600441f48ab28cef046432545e78306503400194090bcd192e4758d4e8bcf179c3ef86470c4a082449b45e78efe1d3c48243e9a81a171c2f891c1116a46f42f4829b0c0e22542f2885b101a179a0c1c183000618a478081190f35060e314940d0162000c0c181050fe20fa478041838306000c31486470fbe1c6ca84877f2382501c1b592c720fe49c4488817f1315060e2538183121d179e7aa8f068307000c31487948163020427f801101620bec2e587e30c1a158a058c0b11b420044001864305d604b60c194068163503400880030c860bac09680b10307060c718412d89fe004432182eb0bce306c8e9800302621594096810d0c2612242528d4e8bcf52dc7308131069104a61378128840313dc10040a181b602822aec67104b905a60b4855d280a4b1c53485bd151d177e60c89d28b8b188c8c091950fbe17149d785c1135117164d885c513f5175625287fa8ba318fc6bc9364874f210c730431f863e0e9a2d6c6130ac516ae48c8a01013626da099c5c9026516669b68bb68b2316444c984ef12dd164627b84f1175115b62b6897308a225d22c6c5330a6a28a22bdcc1723d115b6227844d13011576a0285c50b7e4b1c5d3451f8db2224a143c2870a3d018603095710ab91316262884a85b718fc16d91cd0d15154e5d0870f000d151e95492b08a8b001c68581471bed15060a28d3c82d34434323803d820a386c3ef87e102d1009601e80248a7b1a74749451fa69653a427144318c4e18945f442038862080a287c5c10cbd13f69df85ec89d313cc9b144619d6a3bf40a28f3a87af0f5c2308d3089cf48742f444e58ea217c21fdcc2307f5136e1878307154501869ec954d00c21c02268c5710ade3e4224dc65b254511d624d84751fea0f34800449ba006126c80344c79c6e401c2098ffe898b13145ea836d06e22eba262c36f06e22e4a25ac5210a55127e0a68eee89370edc7ff447587820eec7fc43558cb60d520eac4b503a90f1661883c4886b196ca72432b81760caa1eec19f034216b487486be87af34140a8854087a70f1463483d187a610d41ee83d107ae36d21ecc8ff176a3ada1e9c43507b20f4c1e58dcc87b336e41ec9012886b10d423a83cd079e373a23acdcb07aa408a236d151283e3392230cd6f1a9111765cf8bbb0a0e2ea222bca91153d115622a85710ae63f9222acf810ade3e3221dcfed1fba104c71843bd877a36042b78d86886b405480883db1b6d0ef62b8871c8107020c1de44259b9236542d58dd08833184c30487da87df1c1c37c83b70df5060e0c18f38878f215c1e3432997f60ca470a8d9e878f368c7f683c31fc50ea663b921d27150e764e0813514090ca695f83b71b310c1632d84fd0fc507260bd816b065207241a88305263a13c44b84351972e13c44b2432989de13dc4ca8981263a263a0e4c3c712d5061e1128187039213dc4a1931d12910c165d58b4b263a2e920e4cb21162a2c0c98e8b1a82d307240b4896285d312bc5cc416b8c4e09f427884ef12c901c634e863f09f214540388547086e0ffc6eb803102d50ae69008ed71da10906313939a847f532c65482ac840f2b14402420189de26420edc091011a096a0e4c5bd0e4d05262e48ece82671ee46618e9501a102ce32e80b2826319c433793ec81eb04c430c406d89be06dc888405d88b24aca008c01100ba01b42578ae480db004425a84af00ba18a425280030c862f0c0e486490fbe1c6c17482ad02923bd202ec06d0022190c568801100da017425b84af094a04cc559405d81ea0044257806d00062a942578935038a017427b8ac280bb01742dd9195182a04b44488ae881eb0044036864315a20044252806d095e12dc07a850315660e048b88ac3262e04342de8adf09de429207ac01100da12bc252800300ba16ec56180f509de2b7c8c89317021a0dac71040f5840242941b5810d1bb901b603680f50022000c10384b5095e18a432487df0e5e076a115c75714c9081e00884b513a603d600880f5000608aa099c381040e479207ac0f5002212dc25780030c522c1c43187d281eb13fc00884b7095e01b407a8a5711a22d9207ac003002212bc09986290c921f7481887df00da2a4c8918505110603d45cc8bed0f6e13bc28a8be281eb18a407a406d80da0044001823f095e12d43148e0912e508fe00884b7095e01b431484a5000619243ef871b047e) (ReplayFast.packedGroup 6 0x17040e4c60124e1061e05886f5184e172417d800f030e1ddc0d580c7143e057c48941879f3e469a0c1c0bd06560d120b2c2eb1c1904c614e80e1060651e487040b1816204c40b280171cd226e20b2c1310162059400b94811352005ca4091810fbe1ea442189a7118626d20b2c0b1002e003c0ea4131801e28bc058800f02ca04c400781830c46210c28182fd001e27ac25b84451455060e00b81c88263005c3118a93026105960c1818714f2005c8c087df0e5e1c6c3f082fd0a062a4c43f8a6b0efa0ab4545810d02ca065413a815b1c4a162a0c3ca6b09e62a0a0c1ca6b002e2a4c0c14131882a4652058c003001e04c432182eb030e02c20eaca9323021f7c0e49481135226ac27987b6839327ec50484f30b89061ea6a825f094a0c0c4524183aa5e249209bc3730ab104c64dc8e69145d04b69368902816346043ef871b24da4e72040d4550fed01760f589b2807b0bfc182400fa81a003c01e8501030e196423180b1025a000c321854d010204c41c8805d0cf64652098c5c70bd218fc34e854d29f20c7447080d107fa0bbc09b400f807a4de401e81870162190c09681c9000619343ef872f030604c418e85010cb2118c34e82ef001e00ac01494c704224fec1818330801f0dfc1c3863f063a140432c84630c3a5354740848508fa003c45e8191237647520e4c03d0c8612fca6a40db81b636a20c3c81d007905a60a38edc80bb189c31288de807b02c4096803d00ba02042e3861d0c861a747028131070e0c0417794b702d200a408f858482d318fca7c869d1986475202ec05d007a02040b4805d007a0204258812d000646043ef87dd20621fa43a3872f0e3600f4040805d030e179c9384187894a16f401a818709562c3426c8b72830f09c40ea405d80ba000c5f986470fbe1c6c0c3926d12e1061e0c3952d1235061e5f985bd29fa267a02ec1870c1a00f42e3812d0162190c02e877702630bbc09841878b8e159c02ec03d06fe04b40018bf30c8e1f743c387e50f6a02041009271039213fc5f986470fca1ed43ef872f00ba056c0c384f72996274211ac7e90e8e1f7c397871b047d061e5f994cb030e252a100c03d06fe000c32387e90e8e1f743c390310fca1ed43ef872f0e3602042e3812d0c86080469682ef0476274411a82dd07be173c98e93e716950f7e26c8ba485bb08fc4b24235846a2d3a11dd0d706d6191c3f487470fba1e1c3f2875d0fbe1cbc38d85bd047609c41ef82dd29fa25721efc7e90e8e1f7c397871b047e266a16ec3df073610247ef4271847e261a11dc1d516822c34a518b3a840313fc02e815b040216f466e89d084033374a7e894a839308040e4823502f508060e48200846b2ecc5d394a3173905a625785d6807b02c4321803d016605a4058803d00060b7411a823b08a201c4436423b846a189c3248dd90fbd08d65c485bd178505a601e80b10c8605a4059c071016505a6058803d000605a416e84a700e208d438c87230f1e1fa4324862504fa2fbc4c2845f173508d611a85bd2a12259211ad509130d05a6001905d02d2172c001864d0fbe1f743bf82350c4e113483f836b0ace14bc34d4235846a16f433b8964846b19dc4c3403d97e604b40018643007a19243ef87dd0e5e40c42398271016608d4436823b09fa1364591423b90da08ec5e38bdf0b4e16b2138c4a509f214941388b2288e700f42538bf3000604b432487e90e8e1f7481887df0e3612940b4847309c609c4338847a89c754244c5447b8b96000c8d6828904aa086499e4473911207543db42719e1a43120eacb330b7a2c5201ec16917e6172c09680030c8611cc059803d04e221b40ea815f1a8d09c600186430166191c3ef877f04e20dac2b3852f0c8e1f7433b856d0d3511ce239940683ab44340ea8cdd297111ce23d8671000604b423985971112138c44c459788f619c45f98003025a44340ea94b909c7437c580447397e611cc44481050fe222642e790da88e70dac32387df0efe1cbc886847320fe0754225859729b2138a2d6c4510d3511ee23d94068b2f55044c5447b82d2172c5ff847b053e41c462444fd97822ef45c48645178511ee12e84fd20e109c6963907f0cee260211dcbd1269e25fa0eacb130b7a252c33b8b2a82d3000c321823b094a09c40ea94890c4a16f435381688477171c096861d0c8608ec059833b86020d5211dc00320ba19745449404807b193401e823a85bb46543138625130a4dbc5e0423582d2188c3128899133a4dbc5ee41698c9200f48ca412da81a04b4040829b02d20bf409680b1046a475419e8ce905fa171c45a940717fe0b74816882f01f235c211ac16901620bf42e391c1116a501c5ff888b0c2a181c81682e110c235c209bc5c723822ffc445813682d350340b4812d0b8e470445a85390ba905a6096808123aa0a748ea80b10006187411a83170676171ca06940706aa1a5c1b5816909d611ea11ac23523aa02c430e86430b8e50348e094070bd22ffc2d6860d0c2a181c91a836b11160b8416c88bd197a153c059852311b2165a11ad1d51b42000c2e391c10bd2292411a4171894a190c41d8bc4825b04b44288643178a04b6321812d05fa05c48ea829d016204b42e891d50c7e0c5c17e85c7281a2ffc150888b280e4704816950f0c2a35c417045d1825a190c013450d8a0604740cd42998a02)) (q (ReplayFast.packedGroup 6 0x3fcc7f4842b1f423c740e68e6919c5037e321854308be082c23f817b05de187c08e836b021a140c2ee8cd7186a340c65b81fb020e3d747d08fad1b4608c40e680df1c423022083c11d20aa01f405c810682f7046c08e861f02f617742ed82348417117c28185430c86118c244860f041601841b281f68417140c244845b0c1e047430f82ef0656082c6748e8488c7129408692d482f705ec030423580c248dc0fb8235044a1d149d880a703dd117e0b28010888b13bc322444383d632aa154c2a920d110c639e84990d7d10b6209904b020110561db84428813022444643fb827e050400d80bb20a909e613c90a087d310040cd43df9d0635ac0a38ede87230ec41d780bf16a509be31d865480df2c3c037895e83f309bc08f8e8103f10e1e63b921d0d0d0cae304832a87073e042168f88864b005c192437f8aa61ba41db8dd51e3637547038e6e849f093ca5390a086f744248d5852084ef171c13b40998a6a02621a0c6412a750b7632082dc8663455479142db83d626d2017c02f054a0b6a195c6130c2e39c216bd39705ae1b141438a9a860b0e2404142dda72e03e467e40a981521432151cc0323360b6214ac6110c064a12138c0cb019a1792048c0911a8509b638d872f043d08d63fc822580664ca210fc2ad0fda0bd210ad1c925fe06520b2c64303b20a740b280f483b3150c0ebc1f700c1072680185771f2906fe0df864883571d2485d417ba20e07da0b5c62927ba01c207ac00301ea01c40f185550b7644bc56540f5800601c404bc1e323b101c604b800f00e20ecc0ce865b052a05ac07a4071801e025c038896902f61c2c038800f012e05ac5d8863f0d3a25a445f85b9152653e466185ed0bb20ba421894fc82f701c4007809712d22b1c1388b9882d70184007809700e22c644b49371158e005c11a918080e3025c00781c9052a005c0bd83b3033a13dc038899902d646020bdc295002e06ac7718017035649c404b800f17da2fac3f791950f7617cc0bd40f583ae18fc07a41c98392005c030800f012e2cc43138713035646520e4c00f00c2025c598894704e22aa20d5c00f012e16f414a801717d6265c3138e0882d71f7481887df0e5e260ca6584d9218a056ca6b898c8263141c0ec40b386e611e204bc1c9016613fc0988295002e018410f82250cb218fc07a821502d606ac32484f10fbe025c3ee4225802e25c4a488e08843f16ec58e896d1772196431f80f5056a07146874215a0ba09d47f390a4839302cc0988295002e01848c087df0fd21c6c3978747042a46043ef87dd0c46072404bc09712d908562dd8b1d047e25b20e4c113234d02ce14a8643039208540598898842b072409882950c8608544b8896d00e216ec6c94215842a429408c89f4842b16ec5c88793173907260988295002e085432e81c8842b46043ef871b24e216ec5c88203aa1225b2098c5c1052a04c4101821f09de06ae00b807104fa085432492150a6606aa10fc2030b820a5400b90a504ea04341b58df3232a17d43138a19121e160c509420382620a5410184f709de13cc038897484070a5400b85c10aaa04c413a83730a9646543f787bb141a05ee2fa863f00e209f41fa9385208504c62e08295002e0184101821f026239a42aa84f703ce05ec11293732429089600b899f1056188c99e83071a9a261c8708325276a0694284826d0d29087e03082950406005c10f84f7044a252c311817b2429087e2e0801724e24dac8ca4203802e0a8c0988e6909ee13cc08288991032206c311933d060e353410f90e1064a4ed40d28202854717044449271129e2cbc5a1925324de542207ac61f08b205fc07a417b89ee0dac1b782a302f605ac4318da68547116498b8df318f61294086952312a904c62e0801724e204c214ac061002109d68ca85f31e2109c625782a284bf045c28e42498e120fea11dc631070508a605c829483fb45b40fe421784e619e20eac4fb042d073e0728d32830f13d40e7415582ea05520afc2a519c1041e1bd810681630b2417040618162000c030925702be0c5c265869d0b15057e058800300c2190c0af925705fa22b4470415fa4ae08a418d82fd11c21464096c2eb1ced025e29981872429018603080b103820924030c0b100c20c5c6ad88d90a0a4c542e6815f012e07ac9e389a9135a17fc4da409791660c5c6ad88d90a0a30fc2378bef13362fe4089849280c3062c058864303aa057c0308303012e07ac61e846f1461025e4d189ad012e04b2030c00f1526062c0af80b10c8608a411d85cd03d64bf44da89ad135213dc29990c90b5e26ac03093c68477190c1f442298d1a080628c851b1cce54141a04171908605c20f2c53503b3114404c41d589221cac2ec831b05d63ae20afc00f136227ec5158415122608740af8a1509aa018450f415f922628548648a088163000c0584129894a3d2a058c0b10252057c5018a390b8214cc50e8627205e06fe90a81ab8fbe1f740c3c36b28fd057e09480b11406284451c92530f5e1e0c0ec8a1c8263523c8ca41298162003c51740c789e621c2058c0b10262031a030c4ff08b206fc09480610451031e05882fb0b921bd4613818703aa1ddc0d580c713f2057c48541d58c4620944fa4187830e02c437a8c27053a17248c087e10fbe0bec2e081d50eee06ac99381e50dfa4c4c1fa891083ab) (q (ReplayFast.packedGroup 6 0x3ba21c8c6c902a2474474543658d9205441b243778d920d965558e8a869f3c7c45e8ee8869723bc74543459e5e35ec364815108223a2a195cddb28210c566298c510ce50b7e0b282cf802e39a2109c30709d6197431585cf0a6a487c1a588010e5e1bcca65844b04250ade31c84be8547044c48642859cda36146ce4275a67243320eac65f0e6e1ffc0f1904505e60a2410c81d484af09840e7423f8a020bf437a80570e8908d608b8ddf1c9908c67188fed1b463fc421d803908460282114c2ef1d49083e08b811312a5082e1e283d0840b3fb490c8fe901b638c20fdc4ad216d03ce0be80f3010e01a421782670bfa1b4c2bc816083bf0d3c2068369217e027a0eac5c91bd1073656c848680f74f345164079803e00cc03d807903aa07349289118839b196c00f8031006641dc9b483ee80f3007c03d8c1b003e01ec01981cd03aa1b0c32d860d0c0a19648b191830f92494403c84c90d9e41dc3b4837705e2164c2b9829d10ba087452e41d58cc22a9c8db820e839b007c261807b8cb201ec05f90e50869072e88b8c828337435429b863927c62304067828520d24cba0c7c17b0fda48f20bdc5bf043a536c1564129802e520208dc00324e10446001903c820f00646e140df8e8e1c8c39b823e81af0b9431d82ee80df0f1c03740b18c0e185405894f080cf171c2f49235086e4fd49624051931226843fa894c809728ec93189de806f277c1838a3a803b012c1448037003a5524177404b8096019c029905501da0142033c04b00ce4694076807f20aa035c80281531d61035e08380d7003a100408d80df26bd041e7fd81531d55037e00b8a0126c238d2033c04b00a301447da815315fe3a62025c40121de019c1da83e500961b2c62f8fb31c4e3ebc7db8fb11ef6039421085730859012e03383e521de00dc06b840100963d9c7b18e1d1eae3d847af91a5082605ec74488ef058e1ad47a791370ae60402033c8671cc201fc03e8e990176006c0a2813d1dd9012e877803701ae00741f2804b200e3fe48008fb3002e15448d28eb1028a3be41638f930ae628b49ed8a3280970f941da90ef006e035c20080e50096005c0338037003a0bba025cfff20063edc71b84c700960d348d280851d6a11840c088ef058e1a8c3588f9502221a3a033c0e507ca0ed4877840100ce3ffc8018fb71c6e131c1a691a51d6a045c08986a280cf43bc00e840101be19b43378345234a066c0338007020e341c966856480cf0074094940700cd04a600e8eab0302246206fc32d07ca43bc06b82b3006e0074200856901be19c41a291a501da415400d810700ce3fd47558129030247341638ffd1f1e092c0e585730dc6457c1024107803a100471985511459037e06f80671c4e310c6208cbc81bf3ebc66d8cd91979035e01b801d05d5019e2a88413175d01467da814d1dd900de2008e2901ae00dc8778fcb1f8a104c0288cd11d3623bc35d877900ce01fc03e80bb19cd019e1f284151f8d01467e584011c5243bc7e284131cc2013c1da83e520aa3f447e380bd08420d3420a8773226e1d341d093010ad62fc49138f58803b00740288037806e3f340a98aff1d35014600e80671f96100402880ed294a38a47ac90ef1f8a411c20986b50e9a037c73083e51fa23f1c1a6930081bf007466891e307f5019e00e84011c5201447ac807f20aa014c0278fc51d36054c7e683e51f963f447e3834d2ac5014600e8657299100de24f8fcc803b007401b805121de1d9a028c7672992317c31c83e50b2614fc6c840378802014406f90ef020e063c0e688671cc201f400d803703aa3d8c70e8f571ebe05ec04283cd058e47347a78f6500ce098c0e741d58aa23ebc7558e33025208dc0c082c705be098c7c741cda8ce00720c7c01d28ce007406f90ef27b6063a083c01d00a2037c87793db07f6041c0bd81290aa2519c0c7d2dd08ea27aa094cef7028a3aaa083c3a50039037e3b3801c80a300742b584011c6e3d9c0838fb7046e01447ca80df0252400c1f292dc81bf402406f814d058e3bf2094c4011c6e43bc8038d891ffd041e00e80ed28ce01fa028c1cb059e41ca00ec01d00a2219c6318e610b420fa2028c4bd2572014203bc19b032e03ecaac4051803a100402891a501c20b92028c10723f2064200ec40100ee193c87784bd1cc201fc03e8391017a02ec00e801b08ea084409e805105c2225c6ff890880a301fc05d807d003604f405f8e6105ca08a402840779daa194431d83fb020e301c8c5852d017e13e425a405180a2014c00f801d080202f405d80bf01da01dc1a283ad0cde095c38182271bfe4bf4094417b9d12051477241299ec63d4c7b08e1d1dca3d7c4698c87056d046e80481531d69041e0838145029a3aca083ce5302a63bea06fd00902ae054c0a68daf1d6a557477e40a98006117c3208543020e0bfc08d80a900c20a7402f858906ca100426140a9820e037c32182ef05fe187c1c9860f183602a43b2807c8237041c17f85c901be140c30f91f50919041e2a18a9301be041c08d82db023a13bc9e381d50a9a511a08ec2750252417208dce691351041e2a18a930aa9037e06f866505fe0bf40c7845f0c860bbc30f83a7108652840ef8aab03720a0206fc11b023a117c30f85430c86082c23f817b05de037c86c8c3503f64da422f856b1eba041c18a82a2820f) (ReplayFast.packedGroup 6 0x1067c280091f123cbc21183bf01a601040c080811efe036ca26809e81b7008c7c280bf08164a2c7c140238026008c78f80db1c3e05e479740db8012001401193091e3e004c0ba8f2f02ee3a2c07e81268047004c0ba80050176225a009cf2f0026387c7c280091f12108c00283bf01a6008c7be812f1dd202047bf81451d161b240a680f71f0d0206209944d04a1008e0048f891f0a001405d802304960cbc7bc80ed004b1b24081813c804700247c48f85077e0202009cf8500123e24211800501a603a40758d7b1ef23cbc0318013025e3df4197826504960f2c36f401381d21b22004c24500263cbc00280bb01d2387c07780091efe3e140748e1f082603b47bc8013000a3cbc01283bf04a21ac435d83ab0ef232147c68023025e360c1fe8ee91bde3c7a011c0ed1ef2004c0028f2f0c2a182c05d8cad195e3df41a3832f1286008c3408ee9026a24b2009c0091efe00147978025077e3e140698175048a03b40748f791c3e104c12886b70d761b943bc8c851f1a07347be832f038d00260028f2f004a0efc7c280d307de35ec07680e900a63de470f808500263e1c99083e71f0201a421080f101e603dc74581910082002404e86b101b61d7c7be8267090e3e3207bc3e71cc103ce79783ef1af6014c0748e1f00263e1c07883e7264203b400286150c160efc0798f8b0b26256c946845481e73de47978f7d068e322a078c17502f2060478f8e8b090a43fa077c179112e3c7a012c1a303423df40978ee880273cbc00286150c1602ec6568caf029a008c7744009800a182c30b80bd195a08bc11981fd1eed001679780091af600140ab8f86801300941df8f8501a602ec0748e1f1e5e00247bf8413002605d40c081791d163c7c07d816d1f06130420f81ab18f1004e0748e1f1f0a00247bf8413077e034c12886bb0ef21122004c00905263e02004c0e91c3e3cbc0028f87004a3e140098f7f0012102c7c1835b1486042c2608f1f02f2067c077816101e203dc8e68ee881df1b543bc88f480133e142108f2f01d2387c0028f87004a0efc05d82690ee61dc489b8ccd229223bc74580ef00120e7c24a83a481df03a470f8f2f11de3a2c06980bb013e06bc0ba8179098201160b68f1e80273cbc0748e1f077e3e140698413008a09a43b98771226e1d348a4929706ea0ee404f8ee908ca3a2c0ba9052800b00947c280d300263e04034842101de387c1228f2f000a3dfc209804501e63df47c584150ee61dc489b8ccd229204040d7845509820ff2079cf2f01da3de404283bf1f0a034c13281a31a0100161228f2f01da3de40778e1f1f0a004c7c0802501a602fc02983e7000a102c7c1835b02160e2c78f8485033e3a2c07982571f19001612280ed1ef203bc70f8f8500263e0421083bf01a600147a6944d1575001612283e701da03bc70f80131f0200941df8005055e157c2f840059e5e3e1421083bf01a602ec61d84c108821dc43688ccd229206bc64088ef000a3e0c74584df01f6474478f81a702c106be06980bb11de027c64083d081df0094074809481b70c0c1978297068e227204acf2f072235ea009c025077e3e149908f7f1f16025470f80e901d635ec7bc90590d5a004c3d08f832aae15ac00185a2812b00949908f7f077e3e140698413012a3de40768d7b01b630447c680ef2aae25e47c140ef9efe3e142098025077e034c6568caf0b020d9ca9e8f8281b73cbc3b8914906ee0d2a04ac025012a32bc65680bf0512036c1f280ee81b731dc21985870bdd00967c480db1f02009470f8f2f010a01a47c283bf039e06bc7c28423077e0f8c6bd80ed1ef209847bb83090ee61dc489b8ccd22920c847c183530816549c1b483f909323c7c2608c611dd10c867c2825715763d340e98d3884af104c12b4309877e0d847c242579efe0d6c6c541af9f1a06bc7bc80ed048b35ec79780bb06c906be04280691f0a108c1df80d304ce0c843b7875f182606bc1a7402581b63e047c483091f123e0c0458f2f01d63de40348f85077e009412b8f76804b03a47c280bd074e00941229102804b35ec0128f4c874f1abc3bc83a686133e1421183bf01a60c2422343a7877e3e14211836181a6111a184c0e900d23e1421180d30ede0fa40758f79017e099c1308f8d1eee0ffc0198d3881b73e2406d83091f060d841f78d7b01da0e9c7bc43ef9e5e0f8e1bb81511d150e9e13383a686ef01cc05d83ee86133e1421180bb07c61dcc3b886ab199a45241848f7901d603b470f8f2f081623bc1bb43ef95561b22184c3bf1f0a09947be83ef1c3e0c247bf8c6d052635ea184cc7904a21304266817506123c7a1f7c0e91af63cbc0a886c918ea3a2a1f1c3bf1f0a034c220840b1c3e03ac6768f7881b73e147c4842301b6387c07480eb1ef20f8c6bd80631f0a108c069876f07d3304c1e286c887c70efc6768f8481b7036c79743cb98260f1645e8f1e81b702147c28f8908460efc05e83c5016a018c0008d7b01da3de41e58f8301b608bc11b82331e9a440c7bb43cb80c635ec3b083e50a550f161df8f8501a602fc3b784410826102c7bf8f830f661d847c383e302ae35ea1dfcf85017e0ed41e28f8707960efc7bf8c6b1f010f4674580fb1f050f167c280bf078a3e2c1e687b31efd0f167c28f8107823e2a07dc17502f23c7c07d92f0874f362c7c643a59556))))) (q (q (q (ReplayFast.packedGroup 6 0xdb44f34053808a00042e3856121020b4c95784e70ad2078c01c803f0a5217c4470808309d63294091820f13ce0f6428e8b4680a3054479c4045807e000407940419dc2158a01cc001007e171c2728563280e14e4029855b0715000601f83b523aa171c2f4827b00822384421852b097a00e46d08001016a00fc1da91d50b8e17a413d804111c2210c29584bd007216ac000c00f000646e43658fed1b463e8479c8ff101ca1fdc0318089084606943b7875f081209ac0008fd129420b444604039876a08bc14f81230072003c0018ca50d9608149ec82308073048c1178d071d4e3a8c75484230042346400d80312226415420180b51a423a8401c840b0141010601f852b097a010414d82ee808300fc29484eb0a5612f447091d510860ed46d0812305d60bbc9dc88d9067a01040038085008a01447638ec308162802028cdab08ae026c22e4045801e000c8dc86cb1d0e34c47668ec91d2e3ad4031826b039d010649091991a0e34ec2df811a807f00fc02085c7008a03f428c8092808b011401f8041283e14142e3861d017603340db81bd0376146c8f480b70726475414485e91de650349578d5f03e6329402886730eee190429180af102e057c0b783ec80a300441738aad1e420142057c6ed02420f4c0784045807e01042e380450a32146c049ccc30be1011601f8041283e171c07e80cd037a02dc0228271277901162e3861d281a4abc3b3863928ce21ac04981f306b212ec15f8cee807f171c01f804527220312022c03f0b8e010402280af277a178428d8ed50be246ec25e84bb06ba09dc30e852325ce1a1431b865928ea204c18081910dde2aac0588560815f0dec07e82710bd5011606180ff0a0a01145128a012a1628cc50d8451013228da022c0f7007f4ef407485c7167a09c4a0685f10d96030c21e80e9167a06dc138941f008230ec64d80b7053202bc02285c70be2503495781bb0c3a03b429188a120f243546e38581007d03b6a0685c70c3a32f437b8d62808b171c2f8940d255e017c30e84ff1066219c76c8cbd20d2011483c811f078e16cc4af40e9808203e2061c0c30a4613ac00185c70e5217c421e80e919620dec076950b108e082c2458ee313cd03a62e380c30be21ca421e800f01d2148c27f8003008203fc28280f90542399c64d81b7166a149479440c38082507c2e380c301f203f40db81bd016e171c30e800f01d2000c2f88cbd050103f661d8e5c81f3171c07e85f08187171c0078643002203dca85851b063a17a49138685018503de2e380c586f617c2061d07927f501069de80c50182148407c80c30056542c10880b90052006428280f70d0a07d48f493fb008103e606280c10a4202e400c85c70c3a3b5443e8523097612f497393bd0be20a4419f80f881ff17349de40fd8a32146c73340fb9cce0c0207cc247196103dea0685cd1d26003c51988fd118e23b40f288e281e714ac708852881e3083c5e2822881df29bc2e78a6c81d72a7c1838a4e81d3074c8f940dd80f6329a06dd18902c502d668382828147396c2b98e4a813f033405f80c51cb902767238076812b492c03b40938a6e15843d988a68103220497088a700be31a203ac3070649011685c8639281a01140cd405580063b8a022c6510b8e50349578537070a0f844298592808726dc51b807b223d0106010809305ce00447f488ed071e23f201fc05f07da0e2a012c2d518cd008e91c81848003000479740138246047c07f848880131e940fb40058d9a0562000c001000a35ec0048ee9028a301c7454009917a00146bd800100123a2c0a98f87196643bc7bf8f1f1d1605dc8e68013076a0f947c2838301ca02042008e1e8027000403f4009800a35ec00087c6800b01cc0a886c91d1603e404a8f890026001409f813d117a0b740668f1f18aa555c7bf8f83099a10a47c24005802601cc0ab8f87012a054474586c901f203747c080231e3e0094002812308ca12147bf880f069a047c02a8e1f02f21a8c2098f84800b06e40ba80cd1e3e3e2407c80dd00e6379c7bf880f007e04fc38b8d5305b2302c3108005269250a470f81df080a3e0a002c03f02ea06e47be80cd01963c7c1c18f8901ba120c0028e1f032e077c17f8009099e3e0a002c46502ea06e47be80cb1f02010424b8009000a0d3401f81b91efa033404381a501ba018c02183a1008a1aa403a404583a63d34019834d1efa1d2c1bc854b0aa21014910857d1f063de41a38690808744dc89d826524423de2020cf81007e037464c875b0d5e01d2012c07306c9008e03988bd0d91004e03981571f0e02547c481511d161b2407c80dd195a32bc30586150026387c01c8023059a0a947be8de71efe00941c18511078a3e240d280dd02f23df401c8063001202141138d39045e3e3404e8273227d009645e8f1f02f2077c7c195570b1e34e4004402380e6054474591890d91004e03981511d161b24012918903663c7c0dc8f7d0196015407c82a5023e05d4002800985e23dda002cf7d044e08bc121828d1ef1000605c80bb000a182c79780011c3e03a46bd801302ea05441a28e8b00aa07e2000c0091f123cbc7c28423077e034c04280db08821dc43b7877522921b94011824b013e00040218039016a3d346bd86cb1ef20a2c051402380823a2c7978023017605d40bc804481b73e1420980db1efd) (ReplayFast.packedGroup 6 0x27cc4848653258618ec4e78053a6e226f2025c04b03c6278c4f8800300b1012e4f189ef0b7a27c400180530022003c15789eb13e614cc311804b242a1f7c3ee836b28fe0fda02cd1d9000227aa029c9f100c2078c155908f13c627bc00185bd238a1df44f98af913d1014600082ae8097005c8c04049860e1522022c5351c1501060f585330b7e0874155932328a61c7c38c8049081e1ef48aa8c39047216c42da82f301b205f42068273085606a48a0403f843a0ab40bd83310e3100f60f18070807737d423b40399a0e03d47cf402b8a663082013d38701ae195a006c2470bd5002e1c084ff0fa612e402d8012800f037c32f40018c3a171c000835509f2001c8ea852d15f200e4a068537255e357c1f0800b0c1200342c9400b800213e4003946f0c3a2be401c92af06fa002c421940d02464754365805f0a6e14a4289818d00ce196c6df854f1da2399c8fc82ed1ac5001e033800109f2171c01584e10a2a00042e3802b00ce13e4005800700623252003c00109f2171c015806709c2144c83480270a2e36fc00580070cb614b48de85f11de6399c695940d255e017c031838b090a0bac03740278002009c27c861d0cb61e941a08038804f009c01c861d0002171c6af83548073000427c85c70a52144c77940278b8e002c000861d0675002e30e85c700020d5401e82fd004e00e4005834129b9002e005803b0072009c000861d0b8e0d5417e803d0cb617a48ea815f23fe4bda005c03b0072009c2e380010cb6059c30e835505fa00f430486130c2e00ac9c391c1258a4754005942322124fea01dc001011e023411081908073000401e85c709f214a428992ef0a5a1874013835505fa001c2f48ef3281a4abc19581e326424a8420c86390a9e056c025402b88b20d72013caf90001001e0008af90c3a171c0008355000e0bf4008865b02ce003c32184f9004e210c8ea9209194a14a404f81911de6023c26e815f23fd001e00084f90c3a171c1aa800f000e1584a9a817f005641e412485288057171c2b0853b0c0e185430992af05f6091c4458011209a17ac14382e0800f001c001800f0c86171c091802b053605cc1778ea900a2368a015c00f00be190c00084f90b8e07d483c802b03a217a48ea852915f2063472e91cd0a26399c9df801105de0b5a003c00f0002001c2898517248a18742e383550be2091c07d400789020006000803f0b8e011402993d9000e4704020803b072a01645c7803880b321ac31c80632542447405b40398b8e011400380530002500c44580a10c3a4f640208081013600ec01c803f00b202bc05180b1079227b2058cd2f09323452051c573014639d40a58d1a815f279c1e48d291a3615cc05a40a18c3a0004022805327b2171c00380410102500c83e8039007e02c406180631116000402280530b8e001c020803f00724f6483e861d010202c40618063013600ec4f383c9280602bc2b9856f014205146b040c3821a198c33280b7220a1f640ca81551301020683e813d010206e405b40b1807600e401f8431007602c41cd80af8002011402985c7000e01040319403238202bc1d140b18002011402985c7000e0104a0191c1041e02be28091c703e9026e2e380070082014c02280390002187426180591be20f5c040d07d027e478c31d814e8077171c003804100a6011401c80010076130c03184e700b23d1c6e081511d7d018e2e3861d10d61d9c31c84bb06b233bc15f80808077171c0038041008a470402993d900021874010803b10d61d9c31c84bb06b20d74040907d223a0afc05b82b8807700fc29580450002171c27380390df6016401d80531be2018ca01835d0042001c8e080410c3a193c30c80af27d60a542f88729074646648d185cd0a6a07d4a3a82a3053e14f408a809a815f00fca98406380723cd40a88d9a80b3014c000803f0dde543201dc039008a171c00084e70df6001c0298df11a4e39fc74f835d20fa00ec09f8754807739fc30e863b0c320b043aa400780a64f6402286430072000401f861d0a5e183430a86070a7214ec29b9081062233bc329950320fa016401d813d117a43cc09f80cb29ee08b48b082c704e2001c37480631cd63ab41788e9080c70e8c8cc8d3b0b9e026a003c00700c60e8c8cc8d8d02a21092031ce731d6a0bc474b400780c615cc1d18007015e4b4c48a4063887e018c1d1895b0792346a031c56f077a3a341e4820e807700ec02980452102187430686150002181c67780590a72540c29b83110a76190c01c803f0b8e0f5c0318007201a02bc6978d15093202d42b980b0816b2fbc5f283f5173502c64458d1a815f150c1e4815c80c700e429b80010622018c972815102d1018e2a18001007201143218053210214e4a81861d0c1a18543038cef00b20f5c0318151079205742a240638b8e000401c80450a7614dc02990810a72540c1eb80630ae615bc050814511163582050cd4b294e34d2031c045210214dc01f88e1074500ee02280010c0e194c02990810c3a183430a8cef00b241f429c95030a6e0c449ec8643007200fc2a1806300760f5a031c0591a2604f445e90f3027e53dc09d9161058e09c461b83a31d8634a47578ec500c6085a01dcd13014202bc1e4803b02561692057cf4102963c0a050cd691a5205146a0409b921e246c48881311215024e279924d2576)) (q (ReplayFast.packedGroup 6 0xed431b854303ee4f1c07480df005e030405d80cd0636347c63b9549076a3dc47b98867078635da017c0e90c6e19d406494f9005e02c41509549016a21f2058c85b101a02c2074c6750e5602d443540df8b362882064c675019221f406f800881cb1a7417240df876a150c17280df0e560b0c06b40df8b920ed431b83a9076a17c462b88670609032606492c281af18dc76985d904b1033e65b94190459032633a91e9016b0cf413f8a2700124f1c95a80b50bb2427a05ac2b5286a02d41b78ba4816b23a4a1a8bf881030284906402f85c60c5c017405589660202028c4bb01410026513800900020abc9c48a2480130144321800905fa495c28088e1115a53fc28c9315025900260388001001205940e081f68013078c000898d17c600245e484a7030d002600086590c3e13fc004405180a2015413e80011746000c5fb85bd232a0b2c0f0819c80ab000c734827d0c921f7c38d82ab03c601c400882b500aa18fc18e869d0f7253e473d4055951e29a405a8055150102d6299875704fa06fa017c6370d1600bc1278680812b315c06b86c6811750ac091408980021662020c0230081021e1559093111d008e8ba802280c7005c03140238046000c031c0130c99008e01180631081008e01180891071008e000802303d62152042c7412359008e0458087010a07140898022811702540448001054d02260448095016a022c064882309da206a064c4f109ea232a045c0df016a13ac25d85270a0a022406f8095010e022c89991590e6a04343cb87f30896135c0898822816b037c0448095010e022c05a84ff0976149c28291350f32134c0798822816b02d48a686d6816b022404a8087010a032405a88231906232a064c09500c6021c04288111906227a05ac095010e021405a81c5031102d640d81170f9a12a440f4089812a022405a8af9106902d606f80b522ba477205acaf90112021c04288d7039644ca044c85f226602d404580890e661cd43de86db231e16dc42c80df0c72021c0428c830192315c46740c9810e02242e580c8816b0254043808b011220b405a85c90e661ef48c785b7104e2164064d2e103c64c8a05ac09500c6021c04482f7102102564328501012a471c06494930cb602d4601822d016e033c8a840b58192022c0448cbb19e2327465f4095812a03b4280884d016a021c04588772266456439a810d0f2e477443d8f0d225902d60438089264607ac0008854812b12ec076884c80c7037c05084bd097603c407282fd0a020254031887301d2525c11e84f310dd018e0458089016a196c06486cf0dfa4d3403140e581be03dc07880a1097a129407c82fb01ca03ea07cc087010a202c07c887681cb186c279823d06aa021c04281170f9a024c41180e50f0903ee0438085102a22dc07cc51f190503de06f80a10976206c079c11322b103c605084bb01da03c400088ce81e3021c04481eb264503b608b915881d30224064916d0d9d039636e8c8281bf23ec00088f1231e44d43e240db85be0b3c00840d9862607ba065c54707bd027e086811328be027a062d1b50691030e6268c4f0ce502ae091840100ed028641d80a1216a535406180ab0c024c6c3c2872300ce0ab2055c067024624341ce8e59027e05040ff801b0155030ea6a8067014242d425684a900960e744e09467055a18d450587190e4a0aec851830301860c3c50840c393820e7457c9161140e11443c386350a0a128c2ba8632816704fc2bd80b2816b186c1c940b3803606c2058ce93214102860508a0513ee286427981171079028605885030ece285c50c8843009602848e3846b135a28542cd8c3c8163243c0898001142a27dc27b85c1214902be93792de814700041c440a185fa42d433180a1002a036c8c640a18cc6005439d4035a5b24822009c01301460004050803526f200f43ff40a18b7a0ba2009c4af015e12dc05081ad09fe00d42528003173a17040588b9d0b82000c038898703c60774089801305620dac7a240b1a7960472057c5bb035a00d42528003202e0dac9e58da4814705c4a4440a1895e279a01ac4a529aa00d425780a1130213bc1a840a189ee13c45cb4035894a00d405080010765028657c865d00e2041444c81e30a66044204fd1911325026e13d8278811f151c1ed83cd0a823492046cedb1aca051c73e408186e208d203cc2f502ee0ab2009c013091d01be82287ff0cbe0a240f18737299a0952033c1170545018e32d827480bf13cc059405b95f23e62029c2ff0265012e025805113e5012e029850113ce012c30d805b00be00043b389ef13c627b42c685cf0262063c4f489a70cb60e4a02fc04b00be279a02dc0530a02012c4f3805b0a0a149c02fc4bb13ca4e3c27989e280b7014c17e89cf060e0bfc4f3862d0cfe2004000871b13d63c9415540598646196c03c92e880a701444f98059139e242402985f913ca1bac0254059921201642d489e480b3016c02590b5137a2424936871922aa1c7c3d680010ece27ac4f685310c66112c02f8059134e110c1b591e507ed016602889f300b2064c10c8dc480bf00046ab89ea80b3014402c8909009627cc02f89bd05c601244e7405f8002279c2fc806313da078c155871913d614c4319844b044a2794228805f13d247949be838c80c7012c3b3805f93ca016e25d804a80b300040fb804b10fa) (q (ReplayFast.packedGroup 6 0xa41d48491006900a625d84bd00960004182401981220a7c76a809115f218dc25e84bb00321404291868b29f219b433881db013618dc32c831f01a600b4014825a805b012c92590710105006600c85190a51006625e804b097602f400c802d020e41a41c58082817b026ca7f80d08163172401340918122035431b8253017a02c429384bb2a222be407d40b195f2146c05840bd9daa12ec05e80910216094a06ecfbd07823ee2048c0dd209e0284076866d0ce2095404880e5022203e428c852a822303b4336867109fe095405e810b95f218dc07dc659005103e60688e6d287503b629680dd897a012c92584bb0c6e00042e4838927220e1c04140d58cda1572067caf9001100a601480ce81a700a415440c380521e9204bc02906a90206014849a80ef00a41c9405980520b2202ac02920d900be0148362804f00a4339401d808205ea008ce6914d9002e00e8f328013002c4eb8009014212ec5038011001202844fc84a5009613cc1b6942480470ca40254011801212f48288009097a028407b400b818600bc01181eb002200240059467009601548538bcc801700bc004802303d6170c95a800b097a012c02a94351795002e00880230b8607ac0058501001200bc01380590e46197c5038055009651b4103405980120ac408b92b915a500be004800b0a02008c0f585c3002212ec01386eb001212ec3b3800b01022bb430485310fe64a44086836b1c91009e04b927c804726bc004800b0a02000419682ff0186008c0258015274e02541c486f906e2281a011c00928da008c19680270011008e004800b05fe14040088675065a01649d340118012289c01780c2801f0c1c0374009801628940078a270012014c0008357002201dc312859d01aa239c5758a8b00c60c743ef87e50fba1c6c3da878717ee14d434e801311c214645f1850501a20e6c12081fb0476114c069857f01da174c8ad82ab03d2008a06ac077001e002451286250b3a19243ef87a919f6002c513805306ae39a453440778016003c5138a2500a60d5c00480770b3e02a47348a8c80ef0044005800f144e289402983570002037459c8aeb15162fd4031872b0fbe1fa4181871b0e5e1d1ca674011944a037403b400f81ba28940088a25001e04a4061c001143d003e06a800b01860bfc51280630fbe1cbc38d80dd0556078c0078b390a02039a06ac00b01860bfc06a8a2500c61f7c3d4801715de0dac2dd85330e5e1c6c3ee862300161edca3f84eb01ce03e2061ca250002030c54540d580022fdc06a8a25001602a403187df0f522e9c5fc80c199f6030206ac001144a018c3ef8bf701aa2e9a07cc0dd144a274c52a8b1681ab031c5e640c380c61f7c3d480170a864f1c97180f881570dbc06040978e3240c47868882807b1fa43a387df0e5e418c8d688b92935002e07d804b015600f406a807103c6002c061898d2742018a01ec0ab01ea005c01e8071012e259a01ec0ab01ea018c3ef871b022600f415840ab81f6012c51280ab004d03ee07d8a25122209f425b94fc81f7244407d80ab012903ee0008123022603ec1da8a07143e12cc1b883891d7503ee25d80d481f32a3c0948bf6815702ac06ec0f9144903563e18a13271e281a061c0f515d6000c0b540c19086012a055c0a10976022c02584a5015626045de800104120dc45f140ab81820284045804b094a000405540c1814212ec50340ab822e11349a2938f0e420ce43c183ea811712f405040778566004201cd0eb25f100a6014820c806b08948344029806a030401480190c3e066483d813d024a311c602814b188900d601a80390006335201cc039006a186c1758017194201dc334866b0cce04f4555801b062a41ec0a88c2c807300d430d86690e6200e41758017194201dc0dd852880ef037463740398c3e19a430e866b19aa0d0c00b81b5007203eca1540358216186c334861d0cd6187c06a81f7018601ec01a8c0f0d7a02ac03b8d07189500d6644861b05d619a4335861f02a200d462581b30272022a085c61b0c3a042c06a807a82170354334861d03ee24047338cf51ba500d630e861f02a2052c622803518b10376334866b0cce052c0a28c2d234a0c52061c61d0c3607dc06e40398cd21874335861b0c3e199c09180390185040e1628cf32669039e183821e80af039c06b40538216040403187df02060c7434e80fd29f20004280865905fe014c1c9814901aa034402b80a70b11040e08880170f52000457c8a930f6e51f49d4810325c504460008af90e5a1edc16586990455042e080810580e202d60f180b482070b2c27984ed03d629a207ec1050c6e18fc08089cb0cb217ec1c986370c7e040457c863d1466000407e8bcf020618cc38c95091231041631b863f020218f4519800101fa2be45e7807b11e618dc31f810115f25194081825f15cd040e31b8a0f0c7e040607c801081ff038c06f40fd8a6214d45fe40f9800203e207dd2d900c103e614d81d68193098c06440f7a8da0b92079c4d1039103c63ef806308bd00fe020803e81db189c25040e9a326018a032c1f700e1008e011806481bf008c88740d7804633fa064c02321cd02d693287df00c502c628c8284805f19d400483b5019200bc05a93c7016102d6395886b01ae0b0ca2440b1944203244d785c30cea002406f92b523dd00be06486750012) (ReplayFast.packedGroup 6 0x40601087fe81fb056c38c86a5007903ee06e8fec81f312fc15b865280970e5c02540f58732012a078c3b7009503b61e0804a81bb0f0c02540db879e012a06ac3db009503461e4804a81830f3402540b987aa012a05ac4b30095026e256804a8133130481b40098a260022035c4f90011017e32d8008807f00cc14c402180420262017d453002d008627b8070803300bc00c80010006005c299802115f2002404d80a9014e00fc22881eb0a6602d431a92b6805f196403b8af90032036c01080970002000c00b85bb0e15008657c80090032005c1fa80b901fa00bc343850508da53e4000800300421e2402940218a360064000802100d617bc73380ec805f006457c8009002e02e407e83f501aa00bc00080030b9a1a1463e87c10f022384068805f00a502e657c80090032000400180b90b9a176406e801707ea31f43e087ab018102e627f80190002000c57c800909de17a42e480170a6602e489185052086112c2288c5d00c902e600c85e9017200040018af9001213bc02580f10c7a1e7c06e40f18032000457c846d0012005c1fa85c901db07dc03d82ef1eb502e600c85e90b9219bc07694f90d12216c05c95250e7d03b698a85e90b920064000818b01da012c8918683040103b600c863d01ba188457c8009002e000c2998cfb0f4e16b407640ef819e1272076c06503d6021a075c1eb015100b6016800881d320dc00140e78fde197c8aa8723043d000e0018a2c805f000c017409f8006027a072c00301d5010e001804281bb000c519407b800601ea01bc003006d036e001859081b3000c26240d580062f3a069c003152903460018d06819f000c6ae40c980063002063c003106103160018886817b000c5c940b580062b32054c00314e1029e0018b9e8147000c58f409b8006231204cc0031231025e001896e8123000c494408f800628ea046c003149d02260018a9e810b000c5dd408380062f82040c003129901d600189a080e3000c500406580062a1a031c0031435018600189b680ab000c4ef40538006283a027c00312f901360018088808b166c0254017800628da009c0030b31004622c80088007000400880031226040403187df13f64c4c51540118202000c000801113b2000c03187df0f7e1cbc515801305fe26c410e94c129360c0c517928715f21cac2e68009145201144fd4013800628ac28080630fbe1cbc38d87e113f616f43be800915f2039c5174011800200cc0eb40038006117c03187e1009a004422c80128023004422f40139c1e0022008c011021a430c0314011809a004400980b500e2140c17f804f00c61f7c397871b0f52005c00185c11bf20dac57792930be6277487b84ef00122be40738a38809f02d403040038006014c0278a0280a7041407a404f80220d5c026400393fe000c8c087df0e361ea4026801115de4b8c1b581e300e201dc30793471bf1013622f804f002e018c3ef87a9009a078c9718b91002e4762027c01700c61f7c3d4804d03c64b8c02780530022015403a82ff0a02019203ac01700c61f7c3d481e300aa4b8c38d8202809b004403882ff009e1724321807705de306c200804d20f60972016c2ff0059019603187df0e5e1c6c58e80e71771013e030801105f6172403187df0f52005c0f192e300ca2e442e08097009d01960f180630fbe045c2ca401183b2004201ed3090011004603280f10e36117c00b80630fba004403a80db010602042dd8a9d007a0aaa040c07501e2004406d87b708be005c03187dd01061c6c3d48081055a2a7453f847115dd020e39c8a51149a274c3db8623043501d607887a908be005c05485431526004406d808d00ea00243db80630fc202140418a7314de084c53640758022117c03187e11c1e021453980ef00e902365778a988023117c03187e10a862a4c04685431526014c054845f002e0be4008408d8efa033a040c017060e0202042c0f1148e1ce422f80171cd2031c4e980a905f2292a041c36b06de1df40259319001101962a18064810349c487084eb21bd016e15984db0c5d01562e08136809f002403187e10efa03a427689f4806b0db40254033800214040198035080207c4a75852d009e178a01ac501053a4464061403385fa140401980510712005401a83f70df100d628080c28067140417e8015047e00cc0539257045e0cb4175829d01c2031410a80d9083a030c36083dd0de21b0c57880e3019100ce2808e0d1836093402a402f8e561a2c3448a330a0a173404c402d8b920202014c0852995006676a84bd009600d40148083005200d476a802f0a32146c25e84bb003231dc6388c8f0066007c9a481f527b6012c1eb83f7011e0232014c02f0a32146c76a84bd020e00a404d8d2a80533b5425e924b006a00bc28c804b0976006457c94c900b600b403e8e610036007c014840503220dfc49083d9123d016e76a84bd25b900b602d802d079a0edc7208f71046e3f02016c0dd005a0f0471e82371ed9016e02d809107763eec7b582371c7502467e18f73046e390a02dce3f1f7e08dc7b7402f805e18dc345887d28ea0cf402d402fa71618dc3458ed5097a012c01780350106219c02dc5a10a5100d676a84bd0976028a017c6370cb24f8443e82bd005d00b67b482371c7100a631b805a80333b5400c84bd299212f401483a9092231aca908019097a)))) (q (q (ReplayFast.packedGroup 6 0x3e4015401b803600bc0198057019603e463b88e0801300240348ace8013002402d4003804a000a035c0090bbd01a600484da80cb002490340639aaa000a030c0092549017e9c3800280af12f400140558c76000a029c6390005014600489d8809f00244e9404d80122742025c00913b90126a368002808f002407b8002808700744bb403f803a243201bc4a50ca2000a014c019005100ce25d80028037000c00d8d9f23c600da00dc003006612f4730807d00fe3a8c00d80bb027a042a01ed1e3000500de79b807302a20c9c8c48ea28067000c7f5826f00663a8c8c48ef1029a3cda019c1531e6d00be82880028053008c5088001145e280c27985c12865008e00480950005008600482e4803b00244e980191422019c675401580022822004c00300420004004801d13f60bf4171802901160a6c28080b3002a0e241fb81f7135207ac056401d801200a44fa8601271e27da004c0030012045c05084a50116491c049400980522834001802900420004504801914220b8c4e080a1003a1294004808b140a0fdc843945d00d6030c4d540218006005c0458020803f52dc03f807d1d3a3a8c05f801f01e20eb474f4021804200a40048123013100860018001005200841c4886b05fa0d2443388e118ee008a010c08b0005007600180a1097a000c3328659217200cc0178021003900be0148123005d00ce433818300fd00be01480670d71008600190b90cc61814329802f0cca0054010402f872a52dc3b483f1016e460c88c402ba1ae004a014c0510005008626186f901821c1a00ec1070985004e0688d9b01a2004c7f14005822e4aac002401790d6000a009c0d51fc100463b38002800f16ec4ff40038002015400c8003006600da001c04d0032023c031802102ea0044316809b0026000c283835f0631000e001800700be007407780ea8027001c010804f0052026c008800326aa004c00e81eb018a00ac0ad94cb0e5e005a015c62d007a011c28288011006201c38d878b0e8e0ab4a8084a0803b00748ab4021804200640278003005601d404285c1008500ae010804f0006012401f80970b92033c2e0806e803b1acc0ad8803008d005e31683070e862004831867d0cfe038c0e182670a12035a009c62d00ee017c37080168023004400c808e802300bc00880330056004c4ea80a30096014c02f4013805600440038175003a0c1c017802b00220bfc00180570cc2005c009800f0a6613bc053862d08a2465a02bc02b0022012e003817501dd00be008802b000e05d4001802f0a0e0072017c2ff000e140c0ba803313aa029c2e0804b005d0156421800680a71144063404b89de007602f80ee8023012c00c8085000600440f582ab0e3e1ef42078069002e03242999453187e00747168087187215bc3b1404b800600440f582ab0e3240c4003804b009f00cc02a404b860e498c0ad8063008f18b433f85050a0e00f2008c0330032000c00380e5011a0194044862d008e12e405480d326aa004415680fd07e5011e014862d00d203d402580470cfe19f428285070a16099c01e815b24c635141f981e703da038c06d40298fea00a4282850702b600f2023c801100e1c6c397874705560ab417982f520c6079c023810f04c2067c07f402b80660084001802b0102028c2e0870a805700ac00c85c90042000c0278075012e033c2e0800e809f0064024808e8087197c39b87d5211e01e460a402b807e034c01980030056010c046830b061a00cc010865f0e8e0244054808d0202013c19b80a9004201a4029841b020a109c111405380d2108402b404381a60084074402b81a600840018043005600640428003009f02ac0034043803202240f58002807f00fc01093d3000500fe0698033011a02a4147809080670a6c0008009002e01ec0008003000e1ec40558070800f00cc003850105fa000414d803f032a056c021403f8002000c01980070a02005c29982fd053600249a4809d009e238419a8439007e17bc2e6817b00c100fe92b82a11cce06dc01f404f8002001c14d807b0006002406c87b080670004003829b00f60024026809e805f0c1c073400780a6001c02693450e4600040018c8d0cbe0084276805f00ee00bc054400780aa014c003804d006601dc02f84ed286500ce1b580330002000c1b9801701520064853808e8067078ca03807a800f014c003800100060dcc000807b004202f40268cde800f008400c804d0066020c003804e806700642e48021009a02940198119060e033c03740db821e037a068c0db01a203b46cf40db81f6368a065c0cb1b3203747ea40cb81e2036c6cd40bd817a046404b40338066020a015c02b002d00be0f5802e818f410c00b40ad9e5a35cc0a58ee6814b008485240999d52026474e90d71d3e03b4751409981823a8a019c11900e9002600480c700cd002617e810d29d62384004834901c2495c01980a519364272019c2fd021a53ac0198501032a2384004834901c202b4000801902b6439417180428013140417e8195036e495c7338009054200cca7580ad00360262063c4ff0a52043406394eb1086492c27f82fd032a22f4065876d091a31cc1eb80d501da4b92063c11300a20a6c04880c70002000c020801682173bc40a28f36820f1bec0768706813f008466f40118022027a082c0210fae04043b5841701d5) (ReplayFast.packedGroup 4 0xe014800f0c56000c009801500020c1c02840158cfa4aac400401380460054007c023001e004c01f89f5002e51cc01684451419005e011804f000618ac99a4013801e008c00c8a10801f005c0098117006e006c32e8049008a4c2c96f87af0f06003a00dc01700be045c98580b5273d003e9858477003e4e7a002c1c50009003605c8e86801300d405a94248007173c31585cd004200241818001145619d42a48061122e003416d80650206498ca82884f0cc2056c001400d8606152448b80011456172417f85eb13fe0a242e08333001e1d0c275826c801317342e78021002600240008a2b001a0a241838549058a46b4079891705b61d1c1ca82ff0b92290401389ff09d6143a006c5cd0b9e00840098009000228ac2f5884f0cc2172400682db060e3d9c2b88f4e8013006c2f7856b000228ac2988039051218ac2b58307235a13243a193d50011003600081f70b92003405840218b9e012a00fc65d08d2119c05782ac80130164004401b8586002200bc05500270084004400b808e002601e802f00ae002400b800b00120fec009400b875e0ec401880cd0285002600b802f00660024033802f006600240918057003e00bc0198109001300bc02b80190036492c03f90ef1cc223840c890e500da101c004800a8037006c017803300ae)) (q (ReplayFast.packedGroup 3 0x4c01684ef0035004e00f90a7002500262dd80090faa423c00e82ad00820754009400380060054010930b000a000c05a8117004600b4156939f0e3e1c8432e87ad0f0611dc2fb805d0aad008e08b80b51a1100860018a28803f008ca39401d804601aa00dc02313e9005e0118a0c802b008c5054013804626aa006c023141100260118848800b008c0028389001e048c004801d2616008c00e811900190026011803f00461e6c3009432800b008c02183b3000a00244b440058046048c7cf8043000a008c0918f9f0712003c006c1c51cf9001600780b5038a0034002400f80a20134011804f09e617040119433009d) (q (ReplayFast.packedGroup 2 0x14c002802d022e018a003c0092616000c00884a5000a003401692c70f02113c27687d509d2001a006c00900060044252800d022e07ac98587b10076113450c400d800600442528009261600342798117055a1c843c18477089a299a006c00300221294004930b2849002600c8029001a003c00280170012) (ReplayFast.packedGroup 0 0x2c0008009000e000c4fd84f3152650ca001c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31625 : (runProg 6 (evenMask 217) (s31625,get4 s31625 0) p31625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h29 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s31625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R Z7777 u104 104),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5871 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2952 121),Z6924,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4236,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R Z5277 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,Z6272,Z2173,Z2173⟩,⟨Z3254,(R Z7076 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z424 65),Z4732,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5508,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z6684 u104 104) u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3527,(R Z7267 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z663,(R Z5021 u107 107),Z663,Z663⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨Z2651,Z6811,Z2651,Z2651⟩,⟨Z3710,(R Z7590 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4088 u107 107),(R Z7842 u116 116),(R u65 Z24 65)⟩,⟨(R u29 Z1041 29),(R (R Z5167 u20 20) u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1984 7),Z6000,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z270,Z4452,Z270,Z270⟩,⟨(R u120 Z1228 120),Z5431,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2214,(R (R Z6342 u80 80) u116 116),Z2214,Z2214⟩,⟨Z3337,(R Z7131 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),Z4927,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1600 u93 93),(R Z5607 u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2453 u107 107),(R Z6738 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3569,(R Z7353 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),Z5056,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R (R Z5724 u102 102) u107 107),Z1788,Z1788⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6844 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3756,(R (R Z7650 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4139 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,(R Z5218 u117 117),Z1104,Z1104⟩,⟨(R Z2052 u48 48),Z6066,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3059 121),(R Z7020 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4539 u102 102) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,(R Z5454 u102 102),Z1370,Z1370⟩,⟨Z2295,(R Z6488 u116 116),Z2295,Z2295⟩,⟨Z3385,(R Z7158 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4981,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1654 u128 128),(R Z5643 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2556 u117 117),Z6758,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,(R Z7468 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5092 u20 20) u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1824,(R Z5756 u107 107),Z1824,Z1824⟩,⟨(R u62 Z2789 62),(R Z6867 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3805,(R Z7716 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4176 u20 20) u84 84) u117 117),Z87,Z87⟩,⟨(R u7 Z1132 7),Z5256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6194 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),Z7056,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4608 u107 107) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5475 u107 107),Z1393,Z1393⟩,⟨Z2342,(R Z6584 u104 104),Z2342,Z2342⟩,⟨Z3470,(R Z7198 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z621,Z5001,Z621,Z621⟩,⟨(R u65 Z1698 65),Z5671,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),(R Z6780 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3663,Z7532,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5126 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,Z5788,Z1846,Z1846⟩,⟨(R u120 Z2860 120),(R Z6891 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3860,(R (R Z7749 u28 28) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4052 u20 20) u84 84),(R Z7792 u116 116),(R u1 Z7 1)⟩,⟨Z943,(R (R Z5151 u20 20) u84 84),Z943,Z943⟩,⟨Z1927,Z5964,Z1927,Z1927⟩,⟨(R u121 Z2956 121),Z6928,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4248,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5284 u107 107),Z1182,Z1182⟩,⟨Z2183,(R Z6294 u80 80),Z2183,Z2183⟩,⟨(R Z3259 u128 128),Z7086,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4909 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z5590,Z1560,Z1560⟩,⟨Z2418,Z6715,Z2418,Z2418⟩,⟨Z3533,(R Z7276 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R Z676 u30 30),(R Z5027 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1759 u102 102),(R (R Z5708 u102 102) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2657,(R Z6819 u28 28),Z2657,Z2657⟩,⟨Z3718,(R Z7594 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5178 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6016,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z6992 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,(R Z4480 u107 107),Z290,Z290⟩,⟨(R (R Z1282 u90 90) u93 93),Z5437,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2246 12),Z6368,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3352,(R (R Z7135 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4935,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1604,Z5612,Z1604,Z1604⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6742,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3575,(R Z7393 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R Z5730 u102 102),Z1797,Z1797⟩,⟨Z2729,Z6849,Z2729,Z2729⟩,⟨Z3776,(R Z7683 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4149 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6112 u80 80),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7038 u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4556 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R Z5459 u102 102),Z1376,Z1376⟩,⟨Z2306,(R Z6536 u28 28),Z2306,Z2306⟩,⟨Z3425,(R (R Z7165 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z550 12),Z4986,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5654 u102 102) u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2566,(R Z6762 u116 116),Z2566,Z2566⟩,⟨Z3620,(R (R Z7484 u80 80) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R (R Z5098 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨Z1828,Z5762,Z1828,Z1828⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6872 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3824,(R Z7735 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4188 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5260 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2143,Z6212,Z2143,Z2143⟩,⟨(R u126 Z3205 126),Z7060,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4635 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5480 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2347,Z6608,Z2347,Z2347⟩,⟨Z3475,(R Z7217 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z638,(R Z5006 u102 102),Z638,Z638⟩,⟨(R u65 Z1704 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),(R Z6787 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3670,Z7539,Z3670,Z3670⟩⟩,⟨⟨(R u26 Z881 26),(R (R Z5130 u20 20) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5802 u107 107),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6895,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z3864,(R (R Z7757 u28 28) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4071,(R Z7808 u104 104),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5156 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,Z5976,Z1934,Z1934⟩,⟨(R u121 Z2960 121),(R Z6937 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4336 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),Z5290,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2194,(R Z6308 u80 80),Z2194,Z2194⟩,⟨Z3318,Z7111,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4913 u20 20) u84 84),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1578,Z5597,Z1578,Z1578⟩,⟨Z2427,Z6724,Z2427,Z2427⟩,⟨Z3547,(R Z7295 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z699 u80 80),(R Z5032 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1763 u102 102),(R (R Z5713 u102 102) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2662 u116 116),Z6823,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3735,Z7598,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4508,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5444,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z6416,Z2256,Z2256⟩,⟨Z3372,(R Z7140 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z499 12),(R Z4955 u102 102),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5619 u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),(R Z6746 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R (R Z7421 u80 80) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5067 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),(R Z5742 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2741 u61 61),Z6855,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3783,Z7698,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5246,Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z6162 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7043 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4575 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,(R Z5464 u107 107),Z1384,Z1384⟩,⟨(R Z2318 u61 61),(R Z6554 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3443,Z7175,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z557 12),(R Z4991 u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1668 1),(R Z5661 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,Z6767,Z2576,Z2576⟩,⟨Z3642,Z7501,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z5767,Z1832,Z1832⟩,⟨Z2837,(R Z6883 u116 116),Z2837,Z2837⟩,⟨Z3835,(R (R Z7739 u28 28) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4212 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5266 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2154,(R Z6228 u116 116),Z2154,Z2154⟩,⟨(R u126 Z3209 126),Z7064,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,Z4687,Z387,Z387⟩,⟨(R u29 Z1461 29),Z5487,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2358 62),(R Z6636 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,(R (R Z7252 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u93 93),(R Z5011 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1726,Z5682,Z1726,Z1726⟩,⟨Z2620,Z6797,Z2620,Z2620⟩,⟨Z3690,(R Z7550 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z897,(R (R Z5136 u20 20) u84 84),Z897,Z897⟩,⟨Z1871,(R Z5809 u107 107),Z1871,Z1871⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6899 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨Z3874,(R (R Z7766 u28 28) u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4081,Z7822,(R u65 Z20 65)⟩,⟨Z1023,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1023,Z1023⟩,⟨Z1949,(R Z5990 u28 28),Z1949,Z1949⟩,⟨(R u121 Z2964 121),(R (R Z6941 u80 80) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z265,Z4364,Z265,Z265⟩,⟨(R u120 Z1217 120),(R Z5303 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2207,(R Z6324 u80 80),Z2207,Z2207⟩,⟨Z3326,Z7119,Z3326,Z3326⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4919 u20 20) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1588,(R Z5602 u102 102),Z1588,Z1588⟩,⟨(R u112 Z2435 112),(R Z6733 u80 80),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3563,(R Z7300 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z703,Z5046,Z703,Z703⟩,⟨Z1770,(R (R Z5719 u102 102) u107 107),Z1770,Z1770⟩,⟨Z2668,(R Z6840 u28 28),Z2668,Z2668⟩,⟨Z3741,(R Z7621 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4123 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5189 u20 20) u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),Z6040,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z7009,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4520 u102 102) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5449,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u112 Z2279 112),Z6468,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3378,(R Z7147 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z531,(R Z4962 u117 117),Z531,Z531⟩,⟨Z1633,Z5626,Z1633,Z1633⟩,⟨(R u121 Z2541 121),Z6753,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5072 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R (R Z5749 u102 102) u117 117),Z1820,Z1820⟩,⟨Z2772,(R Z6861 u116 116),Z2772,Z2772⟩,⟨Z3799,Z7705,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4171 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z5250,Z1126,Z1126⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7049,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4588,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z5469 u117 117),Z1389,Z1389⟩,⟨Z2325,Z6570,Z2325,Z2325⟩,⟨Z3454,(R (R Z7192 u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4996,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1689 65),Z5666,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u58 58),Z6772,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3649,(R Z7522 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5121 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z5779 u117 117),Z1836,Z1836⟩,⟨(R u120 Z2856 120),Z6887,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3841,(R (R Z7743 u28 28) u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4220 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u58 58),Z6244,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3231,(R (R Z7072 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),Z4708,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5499 u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6656 u104 104),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3519,(R Z7260 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z654,Z5016,Z654,Z654⟩,⟨Z1736,Z5693,Z1736,Z1736⟩,⟨Z2633,Z6806,Z2633,Z2633⟩,⟨Z3696,(R Z7578 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5140 u20 20) u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R Z5828 u117 117),Z1893,Z1893⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6919,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨Z3878,(R Z7771 u104 104),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R Z7780 u116 116),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5147 u20 20) u84 84) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5956,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2953 121),Z6925,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z194,(R Z4239 u117 117),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5279 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,(R Z6276 u104 104),Z2175,Z2175⟩,⟨Z3256,(R (R Z7077 u80 80) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4904 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z5587 u102 102),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,Z7272,Z3528,Z3528⟩⟩,⟨⟨Z667,(R Z5023 u107 107),Z667,Z667⟩,⟨Z1753,(R Z5703 u117 117),Z1753,Z1753⟩,⟨Z2652,Z6812,Z2652,Z2652⟩,⟨Z3713,(R Z7591 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4091,(R (R Z7844 u104 104) u116 116),(R u65 Z25 65)⟩,⟨Z1046,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z271,Z4464,Z271,Z271⟩,⟨(R Z1229 u84 84),(R Z5432 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2215,(R (R Z6344 u80 80) u116 116),Z2215,Z2215⟩,⟨Z3339,(R (R Z7132 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4928 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1601 u93 93),(R Z5608 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u112 Z2481 112),Z6739,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3570,(R Z7356 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5058 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,(R Z5726 u102 102),Z1790,Z1790⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6846 u28 28) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3757,Z7654,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4140 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5221,Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z6068,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R (R Z7029 u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4540 u102 102) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R (R Z5455 u102 102) u107 107),Z1372,Z1372⟩,⟨Z2297,Z6492,Z2297,Z2297⟩,⟨Z3386,Z7160,Z3386,Z3386⟩⟩,⟨⟨(R Z545 u107 107),(R Z4982 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5649 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2560,(R Z6759 u104 104),Z2560,Z2560⟩,⟨Z3615,(R (R Z7469 u80 80) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5094 u20 20) u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1825,(R (R Z5757 u107 107) u117 117),Z1825,Z1825⟩,⟨(R u62 Z2790 62),Z6868,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,(R (R Z7725 u104 104) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5257,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),(R Z6196 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3198 126),Z7057,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4616 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5476 u107 107),Z1427,Z1427⟩,⟨Z2344,Z6592,Z2344,Z2344⟩,⟨Z3471,(R (R Z7200 u80 80) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z626,(R Z5002 u102 102),Z626,Z626⟩,⟨(R u65 Z1700 65),(R Z5672 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),(R (R Z6783 u28 28) u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3665,(R Z7534 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z864,(R (R (R Z5127 u20 20) u84 84) u102 102),Z864,Z864⟩,⟨Z1848,(R Z5790 u107 107),Z1848,Z1848⟩,⟨Z2868,Z6892,Z2868,Z2868⟩,⟨Z3861,(R (R Z7752 u28 28) u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4055,(R Z7798 u104 104),(R u1 Z12 1)⟩,⟨Z958,(R (R Z5152 u20 20) u84 84),Z958,Z958⟩,⟨Z1928,Z5968,Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R Z6933 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4252,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,Z5286,Z1184,Z1184⟩,⟨Z2185,(R Z6296 u80 80),Z2185,Z2185⟩,⟨(R Z3260 u128 128),(R Z7097 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z436,(R (R (R Z4910 u20 20) u84 84) u102 102),Z436,Z436⟩,⟨Z1562,Z5593,Z1562,Z1562⟩,⟨Z2420,(R Z6716 u80 80),Z2420,Z2420⟩,⟨Z3534,(R (R Z7285 u104 104) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z677 u30 30),(R Z5028 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1760 u102 102),(R Z5709 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2658,Z6820,Z2658,Z2658⟩,⟨Z3719,(R (R Z7595 u28 28) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4105 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z6993 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4484,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5439 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6404,Z2250,Z2250⟩,⟨Z3353,Z7137,Z3353,Z3353⟩⟩,⟨⟨Z493,Z4936,Z493,Z493⟩,⟨(R Z1605 u93 93),(R Z5613 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6743 u104 104),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3579,(R (R Z7401 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5063 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),(R Z5731 u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,Z6850,Z2735,Z2735⟩,⟨Z3778,(R Z7688 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4150 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,Z5242,Z1116,Z1116⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7040,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4559,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,(R (R Z5460 u102 102) u117 117),Z1378,Z1378⟩,⟨Z2308,(R Z6542 u28 28),Z2308,Z2308⟩,⟨Z3427,(R Z7168 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z551 12),(R Z4987 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1659,(R Z5655 u102 102),Z1659,Z1659⟩,⟨Z2570,Z6763,Z2570,Z2570⟩,⟨Z3633,(R (R Z7488 u80 80) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5100 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z5763,Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R Z6874 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3825,(R (R Z7736 u28 28) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5262 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2147,(R Z6216 u104 104),Z2147,Z2147⟩,⟨(R u126 Z3206 126),Z7061,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4636 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5482,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2348,(R Z6610 u104 104),Z2348,Z2348⟩,⟨Z3495,(R Z7228 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z646 u93 93),(R Z5007 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,(R Z5678 u107 107),Z1712,Z1712⟩,⟨Z2613,(R (R Z6788 u80 80) u104 104),Z2613,Z2613⟩,⟨Z3675,(R Z7541 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5132 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5803 u107 107) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6896 u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3866,(R (R Z7759 u28 28) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4076,(R (R Z7810 u104 104) u116 116),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z5980,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z6938 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5299 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2196,(R (R Z6310 u28 28) u80 80),Z2196,Z2196⟩,⟨Z3319,Z7112,Z3319,Z3319⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z4915 u20 20) u84 84),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1584,(R Z5598 u102 102),Z1584,Z1584⟩,⟨(R u112 Z2429 112),Z6725,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3548,(R (R Z7297 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z700 u80 80),Z5034,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1764 u102 102),(R Z5715 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2663 u116 116),Z6826,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3737,(R Z7600 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5185 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7001,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4510,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R Z5445 u107 107),Z1341,Z1341⟩,⟨(R u12 Z2257 12),Z6428,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3373,Z7141,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z500 12),Z4956,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5621 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6748,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R (R Z7444 u28 28) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5068 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R (R Z5743 u102 102) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2743 u61 61),Z6856,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3786,(R Z7700 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4160 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,(R Z5247 u102 102),Z1123,Z1123⟩,⟨(R u57 Z2097 57),(R Z6164 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7044,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z334,(R Z4576 u117 117),Z334,Z334⟩,⟨Z1386,Z5465,Z1386,Z1386⟩,⟨(R Z2319 u61 61),(R Z6556 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3446,Z7176,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z559 12),Z4992,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1672 1),(R Z5662 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u58 58),(R Z6769 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3644,Z7503,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5117 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5775 u117 117),Z1833,Z1833⟩,⟨Z2838,Z6884,Z2838,Z2838⟩,⟨Z3837,(R Z7740 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,Z4215,Z141,Z141⟩,⟨(R u7 Z1149 7),(R Z5267 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u58 58),Z6232,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7066 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5494,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2365 62),Z6644,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R Z7253 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),(R Z5012 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1729,(R Z5683 u117 117),Z1729,Z1729⟩,⟨Z2623,Z6798,Z2623,Z2623⟩,⟨Z3691,(R (R Z7559 u104 104) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z909,(R (R Z5137 u20 20) u84 84),Z909,Z909⟩,⟨Z1873,(R Z5810 u107 107),Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6900,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R (R Z7768 u28 28) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R Z7823 u104 104),(R u65 Z21 65)⟩,⟨(R u29 Z1025 29),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1950,(R Z5992 u28 28),Z1950,Z1950⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z267,Z4368,Z267,Z267⟩,⟨Z1222,(R Z5308 u117 117),Z1222,Z1222⟩,⟨Z2210,(R Z6328 u80 80),Z2210,Z2210⟩,⟨Z3327,(R Z7128 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z473,(R (R Z4920 u20 20) u84 84),Z473,Z473⟩,⟨Z1589,(R Z5603 u102 102),Z1589,Z1589⟩,⟨(R u112 Z2437 112),Z6735,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3564,(R (R Z7302 u80 80) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z704 u80 80),(R Z5047 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1773,(R (R Z5720 u102 102) u107 107),Z1773,Z1773⟩,⟨Z2669,(R Z6841 u28 28),Z2669,Z2669⟩,⟨Z3752,Z7622,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4124 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u30 30),(R (R Z5192 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2022 71),(R Z6044 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7011 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4524 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5450 u117 117),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u112 Z2280 112),Z6472,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3380,Z7148,Z3380,Z3380⟩⟩,⟨⟨(R Z540 u76 76),Z4965,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1634,(R Z5628 u117 117),Z1634,Z1634⟩,⟨(R u121 Z2542 121),(R Z6754 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R (R Z7459 u80 80) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5089 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z5752 u102 102),Z1821,Z1821⟩,⟨(R u62 Z2777 62),Z6863,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3800,(R Z7707 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4172 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5252,Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7051 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4590 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨Z2332,Z6572,Z2332,Z2332⟩,⟨Z3456,(R Z7194 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨(R u65 Z1692 65),Z5667,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2592,Z6773,Z2592,Z2592⟩,⟨Z3651,(R Z7525 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5122 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨(R u120 Z2857 120),Z6888,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3854,(R Z7744 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4223,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),Z5272,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u58 58),Z6248,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7073 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4715 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),Z5502,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6664,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,Z7261,Z3521,Z3521⟩⟩,⟨⟨Z656,(R Z5017 u117 117),Z656,Z656⟩,⟨Z1740,(R Z5694 u117 117),Z1740,Z1740⟩,⟨Z2634,(R Z6808 u28 28),Z2634,Z2634⟩,⟨Z3703,Z7579,Z3703,Z3703⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5142 u20 20) u84 84) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,(R Z5834 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z6920,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,Z7772,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R Z7787 u104 104),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1923 u117 117),Z5958,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z6288 u116 116),Z2177,Z2177⟩,⟨Z3257,(R Z7078 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4906 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1554 29),Z5588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3530,(R Z7273 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R Z673 u30 30),(R Z5024 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1754,(R Z5704 u117 117),Z1754,Z1754⟩,⟨Z2655,Z6815,Z2655,Z2655⟩,⟨Z3715,(R (R Z7592 u28 28) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u93 93),(R (R Z5170 u20 20) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z6008,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z6977 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z284,(R Z4472 u102 102),Z284,Z284⟩,⟨(R u121 Z1276 121),(R Z5434 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6348 u80 80),Z2242,Z2242⟩,⟨Z3341,(R Z7133 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4931,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1602 u93 93),Z5609,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6740,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3572,(R (R Z7357 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5060 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R Z5727 u102 102),Z1791,Z1791⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6847 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3763,(R Z7655 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4142 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5235,Z1108,Z1108⟩,⟨(R (R Z2054 u48 48) u56 56),Z6102,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3079,(R Z7032 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z326 71),(R Z4545 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z5456 u102 102),Z1373,Z1373⟩,⟨Z2302,Z6500,Z2302,Z2302⟩,⟨Z3388,Z7162,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z547 12),Z4983,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5652,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2561,Z6760,Z2561,Z2561⟩,⟨Z3616,(R Z7470 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5096 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1826,(R Z5759 u107 107),Z1826,Z1826⟩,⟨(R u62 Z2792 62),(R Z6869 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3809,(R Z7733 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4183 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5258 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,⟨(R u126 Z3199 126),(R Z7058 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4620 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5477 u107 107) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2345,(R Z6596 u116 116),Z2345,Z2345⟩,⟨Z3472,Z7206,Z3472,Z3472⟩⟩,⟨⟨Z629,(R (R Z5003 u102 102) u107 107),Z629,Z629⟩,⟨(R u65 Z1701 65),(R Z5674 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),(R Z6785 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3666,Z7536,Z3666,Z3666⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5128 u20 20) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1853,(R Z5791 u107 107),Z1853,Z1853⟩,⟨(R Z2877 u117 117),Z6893,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3862,(R Z7753 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,Z7799,(R u1 Z13 1)⟩,⟨Z961,(R (R (R Z5153 u20 20) u84 84) u117 117),Z961,Z961⟩,⟨Z1931,(R Z5972 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2958 121),(R Z6934 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4328 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),Z5287,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2187,(R Z6300 u80 80),Z2187,Z2187⟩,⟨(R Z3261 u128 128),Z7106,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z440,(R (R Z4911 u20 20) u84 84),Z440,Z440⟩,⟨Z1563,(R Z5594 u117 117),Z1563,Z1563⟩,⟨(R Z2423 u48 48),Z6719,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3545,(R Z7288 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z683,Z5030,Z683,Z683⟩,⟨(R Z1761 u102 102),(R Z5711 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2660 u116 116),Z6821,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3722,(R Z7596 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4107 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5181 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z6022 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z6995 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4500 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5441,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2251 12),(R Z6410 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3357,Z7138,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z496 12),Z4953,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6744,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3589,(R Z7403 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,(R (R Z5739 u102 102) u117 117),Z1814,Z1814⟩,⟨Z2738,(R Z6851 u104 104),Z2738,Z2738⟩,⟨Z3780,(R (R Z7695 u28 28) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4151 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R Z5243 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z6130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7041,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4560,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R Z5462 u102 102),Z1379,Z1379⟩,⟨Z2310,(R Z6544 u28 28),Z2310,Z2310⟩,⟨Z3433,(R Z7170 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z553 12),Z4989,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1663 1),(R Z5657 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,(R Z6764 u80 80),Z2572,Z2572⟩,⟨Z3635,(R Z7491 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5101 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z5764 u117 117),Z1830,Z1830⟩,⟨Z2825,(R (R Z6876 u104 104) u116 116),Z2825,Z2825⟩,⟨Z3830,(R Z7737 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4208,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5263 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2149,Z6224,Z2149,Z2149⟩,⟨(R u126 Z3207 126),Z7062,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4644,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5483,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2354 62),(R Z6622 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,Z7239,Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R Z5008 u102 102) u117 117),Z647,Z647⟩,⟨Z1723,(R Z5679 u107 107),Z1723,Z1723⟩,⟨Z2618,(R Z6789 u80 80),Z2618,Z2618⟩,⟨Z3677,(R Z7544 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5133 u20 20) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5806 u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6897,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3868,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4079 u102 102),(R Z7813 u116 116),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1939,Z5984,Z1939,Z1939⟩,⟨(R u121 Z2962 121),(R Z6939 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨Z1210,Z5301,Z1210,Z1210⟩,⟨Z2198,(R (R Z6312 u28 28) u80 80),Z2198,Z2198⟩,⟨Z3322,(R Z7113 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4916 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1585,(R (R Z5599 u102 102) u107 107),Z1585,Z1585⟩,⟨(R u112 Z2430 112),Z6731,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3550,(R Z7298 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z701 u80 80),Z5035,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1765,(R Z5716 u102 102),Z1765,Z1765⟩,⟨(R Z2664 u116 116),(R Z6827 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3738,(R Z7603 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4119,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5186 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7003,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4516 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,Z5446,Z1358,Z1358⟩,⟨(R u12 Z2258 12),(R Z6454 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3375,(R Z7143 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z503 12),(R Z4957 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R (R Z7446 u28 28) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R Z5746 u102 102),Z1818,Z1818⟩,⟨(R Z2744 u61 61),(R Z6858 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3789,Z7701,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4167 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5248,Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z6172,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3120 u128 128),Z7046,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4584,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,Z5467,Z1387,Z1387⟩,⟨(R Z2320 u61 61),(R (R Z6562 u28 28) u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3449,(R Z7178 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z561 12),(R Z4993 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1677 1),(R Z5663 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u58 58),Z6770,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3645,(R Z7512 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨(R Z2848 u56 56),Z6885,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3839,(R Z7741 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4216,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5268 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u58 58),(R Z6236 u80 80),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3211,(R Z7069 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z396 1),(R Z4696 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5495 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2367 62),(R Z6648 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,(R (R Z7255 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨Z1734,Z5685,Z1734,Z1734⟩,⟨Z2629,Z6799,Z2629,Z2629⟩,⟨Z3692,(R Z7562 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5138 u20 20) u84 84) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,Z5823,Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z6901,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3876,Z7769,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R (R Z7825 u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u29 Z1032 29),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6950,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z268,Z4423,Z268,Z268⟩,⟨(R u120 Z1223 120),(R Z5309 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2212,(R (R Z6332 u80 80) u104 104),Z2212,Z2212⟩,⟨Z3328,(R Z7129 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z484,Z4925,Z484,Z484⟩,⟨Z1597,(R (R Z5604 u102 102) u117 117),Z1597,Z1597⟩,⟨Z2441,Z6736,Z2441,Z2441⟩,⟨Z3566,(R Z7303 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z705,Z5050,Z705,Z705⟩,⟨Z1782,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1782,Z1782⟩,⟨Z2674,(R Z6842 u28 28),Z2674,Z2674⟩,⟨Z3753,(R Z7643 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4132 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z5210,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),Z6056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),(R Z7014 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4531 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1368,Z5452,Z1368,Z1368⟩,⟨(R u112 Z2285 112),(R Z6476 u104 104),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3382,(R Z7153 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4979,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1637,Z5631,Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7461 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5090 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5753 u107 107),Z1822,Z1822⟩,⟨(R u62 Z2780 62),(R Z6864 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3801,(R Z7710 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5253,Z1128,Z1128⟩,⟨(R u121 Z2119 121),Z6188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),(R Z7053 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4592 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨Z2334,Z6576,Z2334,Z2334⟩,⟨Z3458,(R Z7195 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u29 Z602 29),(R Z4998 u117 117),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u65 Z1694 65),(R Z5668 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6774 u104 104),Z2596,Z2596⟩,⟨Z3656,(R (R Z7529 u28 28) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z5782,Z1838,Z1838⟩,⟨(R u120 Z2858 120),Z6889,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3858,(R (R Z7746 u28 28) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4224,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5273 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,Z6260,Z2164,Z2164⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7074 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4716 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),(R Z5504 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),(R Z6668 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z7263 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨Z1741,Z5696,Z1741,Z1741⟩,⟨Z2635,Z6809,Z2635,Z2635⟩,⟨Z3707,(R Z7588 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5143 u20 20) u84 84) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R Z5858 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2950 121),(R Z6922 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,Z7773,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R (R Z7789 u104 104) u116 116),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5149 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,Z5960,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6927 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4245,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5283 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z6292,Z2180,Z2180⟩,⟨(R Z3258 u128 128),(R (R Z7080 u80 80) u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4908 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u29 Z1557 29),(R Z5589 u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2413,Z6714,Z2413,Z2413⟩,⟨Z3531,Z7274,Z3531,Z3531⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5025 u107 107) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1758,Z5707,Z1758,Z1758⟩,⟨Z2656,Z6817,Z2656,Z2656⟩,⟨Z3716,(R Z7593 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),(R (R Z5171 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R Z6012 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z6983,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z287,(R Z4478 u107 107),Z287,Z287⟩,⟨(R u121 Z1277 121),Z5435,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z6362 u28 28),Z2245,Z2245⟩,⟨Z3351,(R Z7134 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z491 u90 90),(R Z4933 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1603 u93 93),Z5611,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6741,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3574,(R (R Z7360 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5061 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R (R Z5728 u102 102) u117 117),Z1794,Z1794⟩,⟨Z2726,Z6848,Z2726,Z2726⟩,⟨Z3775,Z7659,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4144 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z5236 u102 102),Z1113,Z1113⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6110 u80 80),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7037,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4548 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R Z5458 u102 102),Z1375,Z1375⟩,⟨Z2304,(R Z6534 u28 28),Z2304,Z2304⟩,⟨Z3390,(R Z7164 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z548 12),Z4985,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5653 u102 102),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2563,Z6761,Z2563,Z2563⟩,⟨Z3619,(R (R Z7472 u80 80) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5097 u20 20) u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1827,(R Z5760 u107 107),Z1827,Z1827⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6871,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3823,(R Z7734 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4184 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5259 u102 102) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,Z6208,Z2141,Z2141⟩,⟨(R u126 Z3204 126),Z7059,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4628,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5479 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2346,Z6600,Z2346,Z2346⟩,⟨Z3473,Z7207,Z3473,Z3473⟩⟩,⟨⟨Z632,(R Z5004 u102 102),Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z5675 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6786 u80 80),Z2611,Z2611⟩,⟨Z3668,(R Z7537 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1859,(R Z5794 u107 107),Z1859,Z1859⟩,⟨(R u120 Z2908 120),Z6894,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3863,(R (R Z7754 u28 28) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4064,(R Z7801 u116 116),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R Z5155 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1933,Z5974,Z1933,Z1933⟩,⟨(R u121 Z2959 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4332,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5288 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2188,(R Z6304 u80 80),Z2188,Z2188⟩,⟨Z3317,(R Z7108 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u29 Z1566 29),Z5596,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2425 u48 48),Z6722,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3546,(R Z7294 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z684,Z5031,Z684,Z684⟩,⟨Z1762,(R Z5712 u102 102),Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z6822,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3733,Z7597,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4108 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5182 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z6024 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4506,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5443 u102 102),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u12 Z2252 12),(R Z6412 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z497 12),Z4954,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1614,Z5616,Z1614,Z1614⟩,⟨Z2507,Z6745,Z2507,Z2507⟩,⟨Z3591,(R (R Z7413 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5065 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),(R Z5741 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2740 u61 61),(R Z6854 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3782,Z7697,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z5245,Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z6132 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,Z7042,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z332 71),Z4567,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,(R Z5463 u102 102),Z1381,Z1381⟩,⟨(R Z2316 u61 61),(R (R Z6550 u28 28) u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3441,(R Z7173 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z555 12),Z4990,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1666 1),(R (R Z5659 u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2573,Z6766,Z2573,Z2573⟩,⟨Z3641,Z7492,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5115 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z5766,Z1831,Z1831⟩,⟨Z2836,(R Z6879 u116 116),Z2836,Z2836⟩,⟨Z3833,(R Z7738 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4211 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5264 u102 102) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z6226 u116 116),Z2151,Z2151⟩,⟨(R u126 Z3208 126),(R Z7063 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4679 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5484 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z6632,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,(R Z7248 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z649 u93 93),(R Z5010 u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1724,Z5681,Z1724,Z1724⟩,⟨Z2619,(R (R Z6791 u80 80) u116 116),Z2619,Z2619⟩,⟨Z3689,(R Z7547 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5807 u107 107) u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6898,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z3873,(R (R Z7764 u28 28) u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4080 u102 102),(R Z7821 u116 116),(R u65 Z19 65)⟩,⟨Z969,(R (R (R Z5160 u20 20) u84 84) u107 107),Z969,Z969⟩,⟨Z1945,Z5988,Z1945,Z1945⟩,⟨(R u121 Z2963 121),(R Z6940 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z262,(R Z4356 u117 117),Z262,Z262⟩,⟨(R u120 Z1212 120),Z5302,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2200,(R Z6316 u80 80),Z2200,Z2200⟩,⟨Z3323,(R Z7116 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1586,(R Z5600 u102 102),Z1586,Z1586⟩,⟨(R u112 Z2431 112),Z6732,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3551,(R Z7299 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R Z702 u80 80),(R Z5043 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1767,(R (R Z5717 u102 102) u107 107),Z1767,Z1767⟩,⟨Z2665,(R Z6839 u28 28),Z2665,Z2665⟩,⟨Z3739,Z7612,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨Z1088,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6036,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3045 121),(R Z7007 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4519 u102 102) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5448,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u12 Z2262 12),Z6460,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨Z519,Z4961,Z519,Z519⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5624 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6752,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5071 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R (R Z5748 u102 102) u117 117),Z1819,Z1819⟩,⟨(R Z2745 u61 61),Z6859,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3795,(R Z7703 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4168 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R Z5249 u107 107),Z1125,Z1125⟩,⟨Z2105,(R Z6176 u80 80),Z2105,Z2105⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7048 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4587,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,Z5468,Z1388,Z1388⟩,⟨(R Z2321 u61 61),(R (R Z6564 u28 28) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3451,(R Z7189 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z564 12),Z4994,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1678 1),Z5664,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2585 u58 58),Z6771,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3647,Z7513,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5119 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z5778,Z1835,Z1835⟩,⟨(R Z2850 u56 56),(R Z6886 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3840,(R Z7742 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z180,(R Z4219 u107 107),Z180,Z180⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u58 58),Z6240,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3230,(R Z7070 u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z398 1),Z4704,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5498,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2368 62),Z6652,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3506,Z7257,Z3506,Z3506⟩⟩,⟨⟨Z653,Z5015,Z653,Z653⟩,⟨Z1735,Z5686,Z1735,Z1735⟩,⟨Z2632,(R Z6804 u116 116),Z2632,Z2632⟩,⟨Z3694,(R Z7568 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R Z5824 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2945 57),(R Z6902 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,Z7770,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4087 u107 107),(R Z7828 u116 116),(R u65 Z23 65)⟩,⟨(R u29 Z1038 29),(R (R Z5166 u20 20) u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1981 7),Z5998,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z269,Z4431,Z269,Z269⟩,⟨(R u120 Z1224 120),Z5312,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2213,(R Z6340 u80 80),Z2213,Z2213⟩,⟨Z3333,(R Z7130 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4926 u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1598,(R Z5606 u102 102),Z1598,Z1598⟩,⟨Z2443,Z6737,Z2443,Z2443⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z5053 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R (R Z5723 u102 102) u107 107),Z1787,Z1787⟩,⟨Z2680,(R (R Z6843 u28 28) u104 104),Z2680,Z2680⟩,⟨Z3754,(R Z7646 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4137 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5211 u102 102),Z1103,Z1103⟩,⟨Z2031,(R Z6062 u28 28),Z2031,Z2031⟩,⟨(R u121 Z3057 121),(R Z7017 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4532 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5453,Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u107 107),Z6484,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3384,(R Z7156 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4980 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1643,Z5642,Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R (R Z7463 u80 80) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5091 u20 20) u84 84) u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1823,(R Z5755 u107 107),Z1823,Z1823⟩,⟨(R u62 Z2781 62),Z6865,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R Z7713 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5254 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6192,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7055,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4604 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5473 u107 107),Z1392,Z1392⟩,⟨Z2336,Z6580,Z2336,Z2336⟩,⟨Z3469,(R (R Z7197 u80 80) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u29 Z609 29),Z5000,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1695 65),Z5670,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z6776,Z2605,Z2605⟩,⟨Z3661,Z7531,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5125 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,(R Z5785 u117 117),Z1839,Z1839⟩,⟨(R u120 Z2859 120),Z6890,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3859,(R Z7748 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4232,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z5276,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6268,Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7075 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4720 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),(R Z5505 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6672,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3525,Z7265,Z3525,Z3525⟩⟩,⟨⟨Z661,Z5020,Z661,Z661⟩,⟨Z1746,(R Z5698 u117 117),Z1746,Z1746⟩,⟨Z2637,Z6810,Z2637,Z2637⟩,⟨Z3708,(R Z7589 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z917,(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),Z917,Z917⟩,⟨(R (R Z1920 u102 102) u117 117),Z5868,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2951 121),Z6923,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,(R Z7774 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31625 ok31625)
